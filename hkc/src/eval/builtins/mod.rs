// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod arith;
mod forms;
mod macros;
mod seq;

use std::borrow::Cow;

use heka_rt::field::Tower;

use crate::source::Span;
use crate::syntax::forest::Datum;

use super::Interpreter;
use super::check;
use super::fault::{Error, Fault, Result, Tag};
use super::term::{self, Scalar, Term};
use super::types::Type;
use super::value::{Function, Kind, Map, Repr, Value, key_eq};

const TYPES: [(&str, Type); 11] = [
    ("bit", Type::Uint(1)),
    ("u8", Type::Uint(8)),
    ("u16", Type::Uint(16)),
    ("u32", Type::Uint(32)),
    ("u64", Type::Uint(64)),
    ("gf8", Type::Field(Tower::B8)),
    ("gf16", Type::Field(Tower::B16)),
    ("gf32", Type::Field(Tower::B32)),
    ("gf64", Type::Field(Tower::B64)),
    ("gf128", Type::Field(Tower::B128)),
    ("gf256", Type::Field(Tower::B256)),
];

/// Effect `^:unsafe (hint e)` calls, which no name reaches.
pub(crate) static HINT: Builtin = Builtin::effect("hint", 1, Some(1), forms::hint);

type Run = fn(&mut Interpreter, &[Value], Span) -> Result<Value>;
type Begin = fn(&mut Interpreter, &[Value], Span) -> Result<Step>;

pub(crate) type Expand = fn(&mut Interpreter, Datum, Span) -> Result<Datum>;

/// What a builtin runs on.
#[derive(Clone, Copy)]
pub(crate) enum Op {
    /// The values of its arguments.
    Function(Run),

    /// The values of its arguments, calling
    /// functions through the machine as it goes.
    Driver(Begin),

    /// Its call form, before analysis.
    Macro(Expand),
}

/// The next step of a builtin that calls functions.
pub(crate) enum Step {
    /// A value to return.
    Done(Value),

    /// A call of the function on the arguments atop the
    /// stack, which resumes the driver with its value.
    Call(Value, usize, Driver),

    /// A tail call of the function on the arguments
    /// atop the stack, its value the builtin's.
    Tail(Value, usize),
}

/// A builtin that calls functions, between two of its calls.
pub(crate) enum Driver {
    /// `map`, `mapv`, `mapcat` and `map-indexed`.
    Map(seq::Mapping),

    /// `filter`, `filterv` and `remove`.
    Filter(seq::Filtering),

    /// `reduce`.
    Reduce(seq::Reducing),

    /// `take-while`, `drop-while`, `every?` and `some`.
    Scan(seq::Scanning),

    /// `update` and `update-in`.
    Update(seq::Updating),

    /// `macroexpand` and `macroexpand-1`.
    Expand(forms::Expanding),
}

impl Driver {
    pub(crate) fn resume(self, interp: &mut Interpreter, value: Value) -> Result<Step> {
        match self {
            Self::Map(state) => state.resume(interp, value),
            Self::Filter(state) => state.resume(interp, value),
            Self::Reduce(state) => state.resume(interp, value),
            Self::Scan(state) => state.resume(interp, value),
            Self::Update(state) => state.resume(interp, value),
            Self::Expand(state) => state.resume(interp, value),
        }
    }
}

/// A function or a macro of the prelude: its name, its
/// arity, whether a call on known values folds, and its code.
pub(crate) struct Builtin {
    pub(crate) name: &'static str,
    pub(crate) min: u8,
    pub(crate) max: Option<u8>,
    pub(crate) pure: bool,
    pub(crate) op: Op,
}

impl Builtin {
    const fn pure(name: &'static str, min: u8, max: Option<u8>, run: Run) -> Self {
        Self {
            name,
            min,
            max,
            pure: true,
            op: Op::Function(run),
        }
    }

    const fn effect(name: &'static str, min: u8, max: Option<u8>, run: Run) -> Self {
        Self {
            name,
            min,
            max,
            pure: false,
            op: Op::Function(run),
        }
    }

    const fn calls(name: &'static str, min: u8, max: Option<u8>, begin: Begin) -> Self {
        Self {
            name,
            min,
            max,
            pure: true,
            op: Op::Driver(begin),
        }
    }

    const fn expansion(name: &'static str, begin: Begin) -> Self {
        Self {
            name,
            min: 1,
            max: Some(1),
            pure: false,
            op: Op::Driver(begin),
        }
    }

    const fn syntax(name: &'static str, expand: Expand) -> Self {
        Self {
            name,
            min: 0,
            max: None,
            pure: false,
            op: Op::Macro(expand),
        }
    }
}

/// The collection a driver or a `for` walks, shared with its
/// caller: a map yields its entries as `[key value]` vectors.
pub(crate) enum Source {
    /// A list, a vector, a set or nil.
    Items(Value),

    /// A map.
    Entries(Map),
}

impl Source {
    pub(crate) fn of(op: &'static str, coll: &Value) -> Result<Self> {
        match &coll.0 {
            Repr::Nil | Repr::List(_) | Repr::Vector(_) | Repr::Set(_) => {
                Ok(Self::Items(coll.clone()))
            }
            Repr::Map(map) => Ok(Self::Entries(map.clone())),
            _ => Err(argument(op, "collection", coll)),
        }
    }

    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Items(coll) => items_of(coll).len(),
            Self::Entries(map) => map.entries().len(),
        }
    }

    pub(crate) fn get(&self, at: usize) -> Result<Value> {
        match self {
            Self::Items(coll) => Ok(items_of(coll)[at].clone()),
            Self::Entries(map) => {
                let (key, value) = &map.entries()[at];

                Value::vector(vec![key.clone(), value.clone()])
            }
        }
    }

    fn take(&self, from: usize, to: usize) -> Result<Vec<Value>> {
        match self {
            Self::Items(coll) => Ok(items_of(coll)[from..to].to_vec()),
            Self::Entries(_) => (from..to).map(|at| self.get(at)).collect(),
        }
    }
}

pub(crate) fn install(interp: &mut Interpreter) -> Result<()> {
    for builtin in tables().into_iter().flatten() {
        let macro_ = matches!(builtin.op, Op::Macro(_));
        bind(
            interp,
            builtin.name,
            Value::func(Function::Builtin(builtin)),
            macro_,
        )?;
    }

    for (name, ty) in TYPES {
        bind(interp, name, Value(Repr::Type(ty)), false)?;
    }

    Ok(())
}

/// Returns the value at `key` of a map, a set, a record
/// or a vector, or `None` where the collection holds none.
pub(crate) fn lookup(
    interp: &mut Interpreter,
    op: &'static str,
    coll: &Value,
    key: &Value,
) -> Result<Option<Value>> {
    let found = match &coll.0 {
        Repr::Map(map) => map.get(key, &mut interp.meter)?.cloned(),
        Repr::Set(set) => {
            let mut found = None;
            for member in set.items() {
                if key_eq(member, key, &mut interp.meter)? {
                    found = Some(member.clone());
                    break;
                }
            }

            found
        }
        Repr::Record(record) => {
            check::needs(interp, op, "key", key)?;

            record.get(key).cloned()
        }
        Repr::Vector(seq) => {
            check::needs(interp, op, "key", key)?;

            index(op, key)
                .ok()
                .and_then(|at| seq.items().get(at))
                .cloned()
        }
        _ => None,
    };

    Ok(found)
}

/// Returns the items of a list, a vector or a set, the entries
/// of a map as `[key value]` vectors, or none for nil.
pub(crate) fn seq_items<'a>(op: &'static str, value: &'a Value) -> Result<Cow<'a, [Value]>> {
    match &value.0 {
        Repr::Nil => Ok(Cow::Borrowed(&[])),
        Repr::List(seq) | Repr::Vector(seq) => Ok(Cow::Borrowed(seq.items())),
        Repr::Set(set) => Ok(Cow::Borrowed(set.items())),
        Repr::Map(map) => map
            .entries()
            .iter()
            .map(|(key, value)| Value::vector(vec![key.clone(), value.clone()]))
            .collect::<Result<Vec<_>>>()
            .map(Cow::Owned),
        _ => Err(argument(op, "collection", value)),
    }
}

pub(crate) fn index(op: &'static str, value: &Value) -> Result<usize> {
    let at = match &value.0 {
        Repr::Int(int) => int.index(),
        Repr::Word(word) => usize::try_from(word.bits()).ok(),
        _ => None,
    };

    at.ok_or_else(|| argument(op, "index from 0", value))
}

/// Reads bit `at` of a word, a static integer or
/// a term, or tower coordinate `at` of a field element.
pub(crate) fn bit(
    interp: &mut Interpreter,
    value: &Value,
    at: &Value,
    span: Span,
) -> Result<Value> {
    check::needs(interp, "bit", "position", at)?;

    let position = index("bit", at)?;
    let value = &check::resolved(interp, value.clone());

    let count = match value.kind() {
        Some(Kind::Word(width)) => Some(u32::from(width)),
        Some(Kind::Field(tower)) => Some(tower.bits()),
        Some(Kind::Int) => None,
        None => {
            return Err(argument(
                "bit",
                "word, field element or static integer",
                value,
            ));
        }
    };

    if let Some(count) = count
        && position >= count as usize
    {
        return Err(Fault::Index {
            index: position as u64,
            count: u64::from(count),
        }
        .into());
    }

    match &value.0 {
        Repr::Word(word) => Ok(Value::bit((word.bits() >> position) & 1 == 1)),
        Repr::Field(field) => Ok(Value::bit(field.coordinate(position as u32) == Some(true))),
        Repr::Int(int) => match int.unsigned() {
            Some(magnitude) => Ok(Value::bit(
                position < 128 && (magnitude >> position) & 1 == 1,
            )),
            None => Err(Fault::Negative("bit").into()),
        },
        _ => {
            if let Some(Term {
                ty: Scalar::Int(var),
                ..
            }) = value.term()
            {
                check::position(interp, var, position, span)?;
            }

            check::derived(
                interp,
                term::Op::Prim("bit"),
                Scalar::Word(1),
                span,
                &[value, at],
            )
        }
    }
}

/// Returns the builtin of the prelude named `name`.
pub(crate) fn named(name: &str) -> Option<&'static Builtin> {
    tables()
        .into_iter()
        .flatten()
        .find(|builtin| builtin.name == name)
}

/// Returns the name of the operation `name` that terms record, one
/// of the builtins or `bit`, which the type `bit` reads when called.
pub(crate) fn prim(name: &str) -> Option<&'static str> {
    match name {
        "bit" => Some("bit"),
        _ => named(name).map(|builtin| builtin.name),
    }
}

pub(crate) fn argument(op: &'static str, expected: &'static str, got: &Value) -> Error {
    Fault::Argument {
        op,
        expected,
        got: Tag::of(got),
    }
    .into()
}

fn bind(interp: &mut Interpreter, name: &str, value: Value, macro_: bool) -> Result<()> {
    let sym = interp.intern(name)?;
    let id = interp.define(interp.core, sym)?;
    let var = interp.var_mut(id);

    if var.value.is_some() {
        return Err(Fault::Duplicate.into());
    }

    var.value = Some(value);
    var.macro_ = macro_;

    Ok(())
}

fn list(interp: &mut Interpreter, items: Vec<Value>) -> Result<Value> {
    interp.allocate(items.len())?;

    Value::list(items)
}

fn vector(interp: &mut Interpreter, items: Vec<Value>) -> Result<Value> {
    interp.allocate(items.len())?;

    Value::vector(items)
}

fn tables() -> [&'static [Builtin]; 4] {
    [
        arith::BUILTINS,
        seq::BUILTINS,
        forms::BUILTINS,
        macros::BUILTINS,
    ]
}

fn items_of(coll: &Value) -> &[Value] {
    match &coll.0 {
        Repr::List(seq) | Repr::Vector(seq) => seq.items(),
        Repr::Set(set) => set.items(),
        _ => &[],
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::Path;

    use crate::eval::{Interpreter, Limits};

    use super::*;

    const PRELUDE: [&str; 152] = [
        "*",
        "*%",
        "+",
        "+%",
        "-",
        "-%",
        "->",
        "->>",
        "/",
        "<",
        "<=",
        "=",
        ">",
        ">=",
        "and",
        "apply",
        "as",
        "assert",
        "assert=",
        "assoc",
        "assoc-in",
        "bit",
        "bit-and",
        "bit-or",
        "bit-shift-left",
        "bit-shift-right",
        "bit-xor",
        "bits",
        "butlast",
        "case",
        "coll?",
        "comment",
        "commit",
        "comp",
        "concat",
        "cond",
        "conj",
        "cons",
        "constantly",
        "contains?",
        "count",
        "dec",
        "defn",
        "defn-",
        "defnative",
        "dissoc",
        "drop",
        "drop-while",
        "empty?",
        "every?",
        "false?",
        "field?",
        "filter",
        "filterv",
        "first",
        "fn?",
        "gensym",
        "get",
        "get-in",
        "gf128",
        "gf16",
        "gf256",
        "gf32",
        "gf64",
        "gf8",
        "hash-map",
        "hash-set",
        "hex",
        "identity",
        "if-not",
        "inc",
        "int?",
        "interleave",
        "into",
        "inv",
        "keys",
        "keyword",
        "keyword?",
        "last",
        "list",
        "list?",
        "macroexpand",
        "macroexpand-1",
        "map",
        "map-indexed",
        "map?",
        "mapcat",
        "mapv",
        "max",
        "merge",
        "min",
        "mod",
        "name",
        "native",
        "next",
        "nil?",
        "not",
        "not=",
        "nth",
        "or",
        "partial",
        "partition",
        "publish",
        "quot",
        "range",
        "record?",
        "reduce",
        "rem",
        "remove",
        "repeat",
        "rest",
        "reverse",
        "rotl",
        "rotr",
        "second",
        "seq",
        "seq?",
        "sequential?",
        "set",
        "set?",
        "shl",
        "shr",
        "slice",
        "some",
        "some?",
        "sqrt",
        "str",
        "string?",
        "symbol",
        "symbol?",
        "take",
        "take-while",
        "true?",
        "type?",
        "u",
        "u16",
        "u32",
        "u64",
        "u8",
        "update",
        "update-in",
        "utf8",
        "vals",
        "vec",
        "vector",
        "vector?",
        "when",
        "when-not",
        "word?",
        "words",
        "xor",
        "zipmap",
    ];

    const FORMS: [&str; 17] = [
        "def",
        "defcircuit",
        "defmacro",
        "defstruct",
        "do",
        "fn",
        "for",
        "hint",
        "if",
        "let",
        "loop",
        "ns",
        "quote",
        "recur",
        "syntax-quote",
        "unquote",
        "unquote-splicing",
    ];

    const KEYS: [&str; 12] = [
        ":budget",
        ":mount",
        ":private",
        ":protocol",
        ":public",
        ":secret",
        ":static",
        ":store",
        ":table",
        ":unroll",
        ":unsafe",
        ":views",
    ];

    #[test]
    fn prelude_names_are_pinned() {
        let tables = [
            arith::BUILTINS,
            seq::BUILTINS,
            forms::BUILTINS,
            macros::BUILTINS,
        ];

        let mut names: Vec<&str> = tables
            .into_iter()
            .flatten()
            .map(|builtin| builtin.name)
            .chain(TYPES.iter().map(|(name, _)| *name))
            .collect();

        names.sort_unstable();

        assert_eq!(names, PRELUDE);
    }

    #[test]
    fn forms_are_special() {
        let mut interp = Interpreter::new(Limits::default()).unwrap();
        for name in FORMS {
            let sym = interp.forest.intern(name).unwrap();
            assert!(interp.known.special(sym), "{name}");
        }
    }

    #[test]
    fn entries_cover_language() {
        let docs = Path::new(env!("CARGO_MANIFEST_DIR")).join("../docs");

        let mut headings = Vec::new();
        for page in fs::read_dir(docs).unwrap() {
            let path = page.unwrap().path();
            if path.extension().is_some_and(|extension| extension == "md") {
                let text = fs::read_to_string(&path).unwrap();
                headings.extend(
                    text.lines()
                        .filter_map(|line| line.strip_prefix("### `")?.strip_suffix('`'))
                        .map(str::to_owned),
                );
            }
        }

        let entries: Vec<&str> = headings.iter().map(String::as_str).collect();
        let names: Vec<&str> = PRELUDE.iter().chain(&FORMS).chain(&KEYS).copied().collect();

        let missing: Vec<&str> = names
            .iter()
            .copied()
            .filter(|name| !entries.contains(name))
            .collect();

        let strays: Vec<&str> = entries
            .iter()
            .copied()
            .filter(|entry| !names.contains(entry))
            .collect();

        assert_eq!(
            (missing, strays, entries.len()),
            (Vec::<&str>::new(), Vec::<&str>::new(), names.len())
        );
    }
}
