// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use heka_rt::field::Tower;
use hekate_core::errors;

use crate::diag::Diagnostic;
use crate::source::Span;
use crate::syntax::SyntaxError;
use crate::syntax::forest::{MAX_DEPTH, Sym};

use super::Interpreter;
use super::analyze::AnalysisFault;
use super::assembly::fault::AssemblyFault;
use super::check::fault::CheckFault;
use super::layout::fault::LayoutFault;
use super::native::LINKED;
use super::schedule::ScheduleFault;
use super::stage::fault::StageFault;
use super::term::{Phase, Scalar};
use super::types::{decimal, uint_name};
use super::value::{Repr, Static, Value};

/// Names the kind of a value in a message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Tag {
    /// `nil`.
    Nil,

    /// Static integer.
    Int,

    /// Word of this width.
    Word(u8),

    /// Element of this field.
    Field(Tower),

    /// String.
    Str,

    /// Keyword.
    Keyword,

    /// Symbol.
    Symbol,

    /// List.
    List,

    /// Vector.
    Vector,

    /// Map.
    Map,

    /// Set.
    Set,

    /// Function.
    Fn,

    /// Type.
    Type,

    /// Record of the struct with this namespace and name.
    Record(Sym, Sym),

    /// Term of this phase and type.
    Term(Phase, Scalar),
}

impl Tag {
    pub(crate) fn of(value: &Value) -> Self {
        match &value.0 {
            Repr::Nil => Self::Nil,
            Repr::Int(_) => Self::Int,
            Repr::Word(word) => Self::Word(word.width()),
            Repr::Field(field) => Self::Field(field.tower()),
            Repr::Str(_) => Self::Str,
            Repr::Keyword(_) => Self::Keyword,
            Repr::Symbol(_) => Self::Symbol,
            Repr::List(_) => Self::List,
            Repr::Vector(_) => Self::Vector,
            Repr::Map(_) => Self::Map,
            Repr::Set(_) => Self::Set,
            Repr::Fn(_) => Self::Fn,
            Repr::Type(_) => Self::Type,
            Repr::Record(record) => Self::Record(record.ty().ns, record.ty().name),
            Repr::Term(term) => Self::Term(term.phase, term.ty),
        }
    }
}

/// Tells why evaluation, or a pass after it, stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Fault {
    /// Symbol that names no local, var or special form.
    Unknown(Sym),

    /// Qualified symbol or require naming namespace not loaded.
    UnknownNamespace(Sym),

    /// Alias bound twice in one `ns` form.
    AliasRebound(Sym),

    /// Alias equal to the name of namespace in scope.
    AliasClash(Sym),

    /// Var read before its definition ran, by namespace and name.
    Unbound(Sym, Sym),

    /// Special form written the wrong way, by the form and what it expects.
    Form(&'static str, &'static str),

    /// `recur` outside the tail of `loop` or `fn`.
    TailRecur,

    /// Unquote outside syntax quote.
    Unquote,

    /// Macro expanded to value that is not Heka data.
    NotData(Tag),

    /// Value with no printed form, such as a function.
    Unprintable(Tag),

    /// Key written twice in map or set literal.
    Duplicate,

    /// Macro expanded to data the reader refuses.
    Syntax(SyntaxError),

    /// Value printed or passed to `macroexpand` whose data the reader refuses.
    Unreadable(Tag, SyntaxError),

    /// Call of value that is not a function.
    NotCallable(Tag),

    /// Call with wrong number of arguments.
    Arity {
        min: u32,
        max: Option<u32>,
        got: u32,
    },

    /// Prelude function given argument it does not take,
    /// by the function, what it takes and what came.
    Argument {
        op: &'static str,
        expected: &'static str,
        got: Tag,
    },

    /// Two operands, or a value and its annotation, of different types.
    Mismatch { expected: Tag, got: Tag },

    /// Array of wrong length.
    Length { expected: u64, got: u64 },

    /// `hex` string with odd count of characters.
    HexCount(u64),

    /// Character of `hex` string that is no hex digit, and its offset.
    HexDigit { found: char, offset: u64 },

    /// Static integer outside the range of type.
    DoesNotFit { value: Static, into: Tag },

    /// Secret input outside the range of type, its value withheld.
    SecretDoesNotFit { into: Tag },

    /// Conversion to narrower type.
    Narrowing { from: Tag, into: Tag },

    /// Cast between bit faces of different widths.
    Width { value: u64, ty: u64 },

    /// Value without bit face where one is needed.
    NoBits(Tag),

    /// Type annotation that is not a type.
    NotAType(Tag),

    /// Struct family used as type before it got its arguments.
    Family,

    /// `(u n)` with n outside 1 to 64.
    WordWidth,

    /// Record built without one of its fields.
    MissingField(Sym),

    /// Record built with keyword it has no field for.
    UnknownField(Sym),

    /// Static arithmetic past the static range.
    Overflow(&'static str),

    /// Checked word arithmetic past the range of its width,
    /// by the operation, its wrapping form and the width.
    WordRange {
        op: &'static str,
        wrapping: &'static str,
        width: u8,
    },

    /// Number wider than a bit where condition goes.
    Condition(Tag),

    /// Bitwise operation or shift of negative static integer.
    Negative(&'static str),

    /// Division by zero, or the inverse of zero.
    DivideByZero,

    /// Index past the end of collection.
    Index { index: u64, count: u64 },

    /// Sequence with no end.
    Unbounded(&'static str),

    /// More evaluation steps than the limit allows.
    Steps(u64),

    /// Collection longer than the limit allows.
    Items(u64),

    /// Evaluation nested deeper than the limit allows.
    Depth(u64),

    /// Evaluation kept more cells alive than the limit allows.
    Cells(u64),

    /// Value nested deeper than the reader accepts.
    TooDeep,

    /// Arena or the name table ran out of 32-bit indices.
    Full,

    /// `assert` whose bit is 0.
    Assertion,

    /// `assert=` whose values differ.
    NotEqual,

    /// `publish` outside circuit run.
    NotPublishing,

    /// Run of name that is not a circuit.
    NotACircuit(Sym),

    /// Circuit parameter without exactly one phase mark.
    Phaseless(Sym),

    /// Secret or public circuit parameter without type.
    Untyped(Sym),

    /// Rust path of `defnative` naming no native hkc links.
    UnknownNative(Sym),

    /// `defnative` signature whose leaf widths differ from its native's.
    NativeSignature(Sym),

    /// Refusal of one call of linked native `at` outside the check.
    NativeCall { at: u16, error: errors::Error },

    /// Check given wrong count of static arguments.
    Statics { expected: u64, got: u64 },

    /// Term where condition decides structure.
    Decides(Tag),

    /// Term as map key or set member.
    Key(Tag),

    /// `recur`, `publish`, `assert` or `assert=` under witness condition.
    UnderWitness(&'static str),

    /// Value the source computes as exact integer,
    /// which the circuit would compute at this type.
    Exact { ty: Tag, start: Option<Span> },

    /// `recur` to function that carries a term or leaves selecting `if`.
    FnRecur,

    /// Fault of the analyzer, which reads each form before it runs.
    Analysis(AnalysisFault),

    /// Fault of the check, which follows a circuit while it runs.
    Check(CheckFault),

    /// Fault of staging, which runs on the finished check.
    Stage(StageFault),

    /// Fault of the schedule, which runs on the staged graph.
    Schedule(ScheduleFault),

    /// Fault of layout, which runs on the schedule.
    Layout(LayoutFault),

    /// Fault of assembly, which runs on the layout.
    Assembly(AssemblyFault),
}

/// Holds a fault with the span of the form that raised it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Error {
    pub(crate) fault: Fault,
    pub(crate) span: Option<Span>,
}

impl Error {
    pub(crate) fn at(self, span: Span) -> Self {
        Self {
            fault: self.fault,
            span: self.span.or(Some(span)),
        }
    }

    /// Withholds the value a fit fault reports on secret input.
    pub(crate) fn withheld(self, secret: bool) -> Self {
        match self.fault {
            Fault::DoesNotFit { into, .. } if secret => Self {
                fault: Fault::SecretDoesNotFit { into },
                span: self.span,
            },
            _ => self,
        }
    }
}

impl From<Fault> for Error {
    fn from(fault: Fault) -> Self {
        Self { fault, span: None }
    }
}

pub(crate) type Result<T> = core::result::Result<T, Error>;

/// Renders `error` with the calls it unwound
/// through and the values a failed check saw.
pub(crate) fn diagnostic(interp: &Interpreter, error: Error) -> Diagnostic {
    let mut diagnostic = Diagnostic::error(error.span, message(interp, error.fault));

    if let Fault::Exact {
        start: Some(start), ..
    } = error.fault
    {
        diagnostic = diagnostic.with_note(start, "the integer starts here");
    }

    if let Some(span) = error.span {
        for detail in &interp.detail {
            diagnostic = diagnostic.with_note(span, detail.clone());
        }
    }

    for (span, note) in &interp.notes {
        diagnostic = diagnostic.with_note(*span, note.clone());
    }

    for &span in &interp.trace {
        diagnostic = diagnostic.with_note(span, "called from here");
    }

    diagnostic
}

pub(crate) fn message(interp: &Interpreter, fault: Fault) -> String {
    let name = |sym: Sym| interp.forest.name(sym);

    match fault {
        Fault::Unknown(sym) => format!("unknown name `{}`", name(sym)),
        Fault::UnknownNamespace(sym) => format!("unknown namespace `{}`", name(sym)),
        Fault::AliasRebound(sym) => format!("alias `{}` is bound twice", name(sym)),
        Fault::AliasClash(sym) => format!(
            "alias `{}` is also the name of a namespace in scope",
            name(sym)
        ),
        Fault::Unbound(ns, sym) => format!(
            "`{}/{}` is used before its definition runs",
            name(ns),
            name(sym)
        ),
        Fault::Form(form, expected) => format!("`{form}` expects {expected}"),
        Fault::TailRecur => String::from("`recur` must be the last step of a `loop` or a `fn`"),
        Fault::Unquote => String::from("`~` and `~@` work only inside a syntax quote"),
        Fault::NotData(tag) => format!(
            "macro expanded to {}, which is not Heka data",
            describe(interp, tag)
        ),
        Fault::Unprintable(tag) => format!("{} has no printed form", describe(interp, tag)),
        Fault::Duplicate => String::from("a key appears twice in this literal"),
        Fault::Syntax(error) => format!(
            "macro expanded to data the reader refuses: {}",
            Diagnostic::from(error).message
        ),
        Fault::Unreadable(tag, error) => format!(
            "{} is data the reader refuses: {}",
            describe(interp, tag),
            Diagnostic::from(error).message
        ),
        Fault::NotCallable(tag) => format!("{} is not a function", describe(interp, tag)),
        Fault::Arity { min, max, got } => match max {
            Some(max) if max == min => {
                format!("expected {}, got {got}", counted(min.into(), "argument"))
            }
            Some(max) => format!("expected {min} to {max} arguments, got {got}"),
            None => format!(
                "expected at least {}, got {got}",
                counted(min.into(), "argument")
            ),
        },
        Fault::Argument { op, expected, got } => {
            format!("`{op}` takes {expected}, got {}", describe(interp, got))
        }
        Fault::Mismatch { expected, got } => format!(
            "expected {}, got {}",
            describe(interp, expected),
            describe(interp, got)
        ),
        Fault::Length { expected, got } => {
            format!("expected {}, got {got}", counted(expected, "item"))
        }
        Fault::HexCount(count) => format!(
            "`hex` reads two digits a byte, and its string holds {}",
            counted(count, "character")
        ),
        Fault::HexDigit { found, offset } => format!(
            "`hex` reads hex digits alone, and its string holds {found:?} at offset {offset}"
        ),
        Fault::DoesNotFit { value, into } => {
            format!(
                "{} does not fit {}",
                decimal(value),
                type_word(interp, into)
            )
        }
        Fault::SecretDoesNotFit { into } => {
            format!("secret input does not fit {}", type_word(interp, into))
        }
        Fault::Narrowing { from, into } => {
            let hint = match into {
                Tag::Field(tower) if tower.bits() > 64 => {
                    "take its bits with `slice`, 64 at a time, and join them with `as`"
                }
                _ => "take its bits with `slice`",
            };

            format!(
                "{} does not fit {}: {hint}",
                type_word(interp, from),
                type_word(interp, into)
            )
        }
        Fault::Width { value, ty } => {
            format!("value has {value} bits and the type has {ty}")
        }
        Fault::NoBits(tag) => format!(
            "{} has no bits; a word, a field element, a record or an array has",
            describe(interp, tag)
        ),
        Fault::NotAType(tag) => format!(
            "type annotation must evaluate to a type, got {}",
            describe(interp, tag)
        ),
        Fault::Family => String::from("struct family names no type until it gets its arguments"),
        Fault::WordWidth => String::from("word has 1 to 64 bits"),
        Fault::MissingField(sym) => format!("record needs the field :{}", name(sym)),
        Fault::UnknownField(sym) => format!("struct has no field :{}", name(sym)),
        Fault::Overflow(op) => format!("`{op}` leaves the static range of +-(2^128 - 1)"),
        Fault::WordRange {
            op,
            wrapping,
            width,
        } => format!(
            "`{op}` leaves the range of {}: write `{wrapping}` to wrap",
            describe(interp, Tag::Word(width))
        ),
        Fault::Condition(tag) => format!(
            "number in a condition must be a bit, got {}",
            describe(interp, tag)
        ),
        Fault::Negative(op) => format!("`{op}` takes static integers from 0 up"),
        Fault::DivideByZero => String::from("division by zero"),
        Fault::Index { index, count } => {
            format!(
                "index {index} is past the end of {}",
                counted(count, "item")
            )
        }
        Fault::Unbounded(op) => format!("`{op}` with no bound is an endless sequence"),
        Fault::Steps(limit) => format!("evaluation exceeded the limit of {limit} steps"),
        Fault::Items(limit) => format!("collection exceeded the limit of {limit} items"),
        Fault::Depth(limit) => format!("evaluation nests deeper than {limit} levels"),
        Fault::Cells(limit) => format!("evaluation keeps more than {limit} cells alive"),
        Fault::TooDeep => format!("values nest deeper than {MAX_DEPTH} levels"),
        Fault::Full => String::from("too many names or forms in one interpreter"),
        Fault::Assertion => String::from("assertion failed"),
        Fault::NotEqual => String::from("`assert=` failed: the values differ"),
        Fault::NotPublishing => {
            String::from("`publish` records a public value only while a circuit runs")
        }
        Fault::NotACircuit(sym) => format!("`{}` is not a circuit", name(sym)),
        Fault::Phaseless(sym) => format!(
            "parameter `{}` needs one phase: `^:static`, `^:secret` or `^:public`",
            name(sym)
        ),
        Fault::Untyped(sym) => format!(
            "parameter `{}` needs a type: secret and public values enter the circuit as cells",
            name(sym)
        ),
        Fault::UnknownNative(sym) => format!(
            "`{}` names no native chiplet hkc links, which are {}",
            name(sym),
            LINKED
                .iter()
                .map(|linked| format!("`{}`", linked.path))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Fault::NativeSignature(sym) => {
            let path = name(sym);
            match LINKED.iter().find(|linked| linked.path == path) {
                Some(linked) => format!(
                    "signature of `{path}` gives other leaves than the native, \
                     which takes {} and returns {}",
                    words(linked.args),
                    words(linked.results)
                ),
                None => format!("signature of `{path}` names no native hkc links"),
            }
        }
        Fault::NativeCall { at, error } => format!(
            "internal: native `{}` refuses its call: {error}",
            LINKED[at as usize].path
        ),
        Fault::Statics { expected, got } => format!(
            "circuit takes {}, got {got}",
            counted(expected, "static argument")
        ),
        Fault::Decides(tag) => format!(
            "condition that decides structure must be static, got {}",
            describe(interp, tag)
        ),
        Fault::Key(tag) => format!(
            "map keys and set members must be static, got {}",
            describe(interp, tag)
        ),
        Fault::UnderWitness(op) => format!(
            "`{op}` under a witness condition: a secret would decide the circuit's structure"
        ),
        Fault::Exact { ty, .. } => {
            let ty = type_word(interp, ty);

            format!(
                "source computes this integer exactly, and the circuit would compute it \
                 as {ty}: give the integer its type where it starts, `(as {ty} ...)`"
            )
        }
        Fault::FnRecur => String::from(
            "`recur` to a function from a selecting `if` or with a witness or fixed value: \
             write the recursion as a `loop`",
        ),
        Fault::Analysis(fault) => fault.message(interp),
        Fault::Check(fault) => fault.message(interp),
        Fault::Stage(fault) => fault.message(),
        Fault::Schedule(fault) => fault.message(),
        Fault::Layout(fault) => fault.message(),
        Fault::Assembly(fault) => fault.message(interp),
    }
}

/// Names the kind of value `tag` stands for, as a message reads it.
pub(crate) fn describe(interp: &Interpreter, tag: Tag) -> String {
    match tag {
        Tag::Nil => String::from("nil"),
        Tag::Int => String::from("static integer"),
        Tag::Word(_) | Tag::Field(_) => type_word(interp, tag),
        Tag::Str => String::from("string"),
        Tag::Keyword => String::from("keyword"),
        Tag::Symbol => String::from("symbol"),
        Tag::List => String::from("list"),
        Tag::Vector => String::from("vector"),
        Tag::Map => String::from("map"),
        Tag::Set => String::from("set"),
        Tag::Fn => String::from("function"),
        Tag::Type => String::from("type"),
        Tag::Record(..) => format!("{} record", type_word(interp, tag)),
        Tag::Term(phase, ty) => {
            let ty = match ty {
                Scalar::Word(width) => uint_name(width).into_owned(),
                Scalar::Field(tower) => String::from(tower.name()),
                Scalar::Int(_) => String::from("integer"),
            };

            format!("{} {ty}", phase.word())
        }
    }
}

/// Names the type of `tag` where it has one, else its kind.
pub(crate) fn type_word(interp: &Interpreter, tag: Tag) -> String {
    match tag {
        Tag::Word(width) => uint_name(width).into_owned(),
        Tag::Field(tower) => String::from(tower.name()),
        Tag::Record(ns, name) => format!("{}/{}", interp.forest.name(ns), interp.forest.name(name)),
        _ => describe(interp, tag),
    }
}

/// Writes `count` of `noun`, its plural unless the count is one.
pub(crate) fn counted(count: u64, noun: &str) -> String {
    match count {
        1 => format!("1 {noun}"),
        _ => format!("{count} {noun}s"),
    }
}

fn words(widths: &[u8]) -> String {
    let mut runs: Vec<(u8, u64)> = Vec::new();
    for &width in widths {
        match runs.last_mut() {
            Some((last, count)) if *last == width => *count += 1,
            _ => runs.push((width, 1)),
        }
    }

    let runs: Vec<String> = runs
        .iter()
        .map(|&(width, count)| format!("{} of {width} bits", counted(count, "word")))
        .collect();

    runs.join(" then ")
}
