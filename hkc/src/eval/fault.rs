// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use heka_rt::field::Tower;
use heka_rt::fill;
use hekate_core::errors;

use crate::diag::Diagnostic;
use crate::source::Span;
use crate::syntax::SyntaxError;
use crate::syntax::forest::{MAX_DEPTH, Sym};

use super::Interpreter;
use super::check::MAX_PATHS;
use super::layout::BUDGET;
use super::native::LINKED;
use super::term::{Phase, Scalar};
use super::types::{decimal, uint_name};
use super::value::{Repr, Static, Value};

/// Names the kind of a value in a message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Tag {
    /// `nil`.
    Nil,

    /// A static integer.
    Int,

    /// A word of this width.
    Word(u8),

    /// An element of this field.
    Field(Tower),

    /// A string.
    Str,

    /// A keyword.
    Keyword,

    /// A symbol.
    Symbol,

    /// A list.
    List,

    /// A vector.
    Vector,

    /// A map.
    Map,

    /// A set.
    Set,

    /// A function.
    Fn,

    /// A type.
    Type,

    /// A record of the struct with this namespace and name.
    Record(Sym, Sym),

    /// A term of this phase and type.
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

/// Tells why evaluation stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Fault {
    /// A symbol that names no local, var or special form.
    Unknown(Sym),

    /// A qualified symbol or a require naming a namespace not loaded.
    UnknownNamespace(Sym),

    /// A qualified symbol naming a loaded namespace not required here.
    Unrequired(Sym),

    /// A private var named from another namespace, by namespace and name.
    Private(Sym, Sym),

    /// An alias bound twice in one `ns` form.
    AliasRebound(Sym),

    /// An alias equal to the name of a namespace in scope.
    AliasClash(Sym),

    /// A var read before its definition ran, by namespace and name.
    Unbound(Sym, Sym),

    /// A special form written the wrong way: the form, and what it expects.
    Form(&'static str, &'static str),

    /// A form defining a var below the top level of a namespace.
    Nested(Sym),

    /// A `recur` outside the tail of a `loop` or a `fn`.
    TailRecur,

    /// A `recur` with the wrong number of values.
    RecurArity { expected: u32, got: u32 },

    /// An unquote outside a syntax quote.
    Unquote,

    /// A syntax quote inside another.
    NestedQuote,

    /// A macro expanded to a value that is not Heka data.
    NotData(Tag),

    /// A value with no printed form, such as a function.
    Unprintable(Tag),

    /// A qualified symbol where a local name goes.
    Qualified(Sym),

    /// A definition named with a character outside printable ASCII.
    Ascii(Sym),

    /// A key written twice in a map or set literal.
    Duplicate,

    /// A macro expanded to data the reader refuses.
    Syntax(SyntaxError),

    /// A value printed or passed to `macroexpand` whose data the reader refuses.
    Unreadable(Tag, SyntaxError),

    /// A call of a value that is not a function.
    NotCallable(Tag),

    /// A call with the wrong number of arguments.
    Arity {
        min: u32,
        max: Option<u32>,
        got: u32,
    },

    /// A prelude function given an argument it does not take:
    /// the function, what it takes and what came.
    Argument {
        op: &'static str,
        expected: &'static str,
        got: Tag,
    },

    /// Two operands, or a value and its annotation, of different types.
    Mismatch { expected: Tag, got: Tag },

    /// An array of the wrong length.
    Length { expected: u64, got: u64 },

    /// A `hex` string with an odd count of characters.
    HexCount(u64),

    /// A character of a `hex` string that is no hex digit, and its offset.
    HexDigit { found: char, offset: u64 },

    /// A static integer outside the range of a type.
    DoesNotFit { value: Static, into: Tag },

    /// Secret input outside the range of a type, its value withheld.
    SecretDoesNotFit { into: Tag },

    /// A conversion to a narrower type.
    Narrowing { from: Tag, into: Tag },

    /// A cast between bit faces of different widths.
    Width { value: u64, ty: u64 },

    /// A value without a bit face where one is needed.
    NoBits(Tag),

    /// A type annotation that is not a type.
    NotAType(Tag),

    /// A struct family used as a type before it got its arguments.
    Family,

    /// `(u n)` with n outside 1 to 64.
    WordWidth,

    /// A record built without one of its fields.
    MissingField(Sym),

    /// A record built with a keyword it has no field for.
    UnknownField(Sym),

    /// Static arithmetic past the static range.
    Overflow(&'static str),

    /// Checked word arithmetic past the range of its width:
    /// the operation, its wrapping form and the width.
    WordRange {
        op: &'static str,
        wrapping: &'static str,
        width: u8,
    },

    /// A number wider than a bit where a condition goes.
    Condition(Tag),

    /// A bitwise operation or a shift of a negative static integer.
    Negative(&'static str),

    /// A division by zero, or the inverse of zero.
    DivideByZero,

    /// An index past the end of a collection.
    Index { index: u64, count: u64 },

    /// A sequence with no end.
    Unbounded(&'static str),

    /// More evaluation steps than the limit allows.
    Steps(u64),

    /// A collection longer than the limit allows.
    Items(u64),

    /// Evaluation nested deeper than the limit allows.
    Depth(u64),

    /// Forms nested deeper than the analyzer allows once macros expanded.
    Nesting(u64),

    /// Evaluation kept more cells alive than the limit allows.
    Cells(u64),

    /// A value nested deeper than the reader accepts.
    TooDeep,

    /// An arena or the name table ran out of 32-bit indices.
    Full,

    /// An `assert` whose bit is 0.
    Assertion,

    /// An `assert=` whose values differ.
    NotEqual,

    /// A `publish` outside a circuit run.
    NotPublishing,

    /// A run of a name that is not a circuit.
    NotACircuit(Sym),

    /// A circuit parameter without exactly one phase mark.
    Phaseless(Sym),

    /// A secret or public circuit parameter without a type.
    Untyped(Sym),

    /// Parameter of table function without type.
    TableParameter(Sym),

    /// Loop in another loop's body whose trip count differs between rows.
    TripChanges,

    /// Loop unrolled by this count, which its trip count is no multiple of.
    UnrollTrip(u32),

    /// Loop that runs on rows inside the body of unrolled loop.
    UnrollNested,

    /// Loop unrolled by this count whose copies take more paths than budget.
    UnrollPaths(u32),

    /// Loop with no witness binding whose body computes witness values.
    SliceWitness,

    /// Effect or table call in loop with no witness binding.
    SliceEffect,

    /// Assertion of fixed value that fails.
    FixedAssertion,

    /// Table that outgrows 2^31 rows.
    TableRows,

    /// Witness op with no constraint form on its operand types.
    Lowering(&'static str),

    /// Entry of witness op that counts the op's
    /// arguments differently, compiler fault.
    Miscount(&'static str),

    /// Entry of witness op that refuses the faces layout planned.
    Faces(&'static str),

    /// Constraint whose degree passes the budget layout plans.
    Degree(u32),

    /// Table whose bytes per row pass the `:budget` of its
    /// definition, `cuts` of its values cut for the terms they save.
    Budget { bytes: u32, budget: u32, cuts: u32 },

    /// Name or type of the circuit with no Rust form `hkc build` prints.
    Rust(&'static str),

    /// Name of parameter, record field or struct left with characters
    /// Rust refuses once its uppercase letters and `-` are mapped.
    RustName(Sym),

    /// Name printing as Rust name another name of the emitted file takes.
    RustClash(Sym),

    /// Refusal of one of hekate's circuit validators.
    Circuit(errors::Error),

    /// Value the named reader reads with no column placed.
    Unplaced(&'static str),

    /// Value the named reader reads on no row of its scope.
    Unready(&'static str),

    /// Column layout reads whole that one value does not fill alone.
    Reused,

    /// Fixed column whose rows come out of order or past their block.
    Rows,

    /// Witness cell its trace does not hold.
    Trace,

    /// Main table the schedule gave no rows.
    NoRows,

    /// Mounted table the schedule gave other height than its host.
    MountRows(u32),

    /// Native table without hooks.
    Unhooked(u32),

    /// Native table with blocks no call answers.
    Unanswered(u32),

    /// Native table filling other count of traces than its native's tables.
    NativeTables(u32),

    /// Refusal of the hooks of native `table`.
    NativeHook { table: u32, error: errors::Error },

    /// Rust path of `defnative` naming no native hkc links.
    UnknownNative(Sym),

    /// `defnative` signature whose leaf widths differ from its native's.
    NativeSignature(Sym),

    /// Refusal of one call of linked native `at` outside the check.
    NativeCall { at: u16, error: errors::Error },

    /// Check step taken outside the check, pass or copy it belongs to.
    Progress(&'static str),

    /// A check given a wrong count of static arguments.
    Statics { expected: u64, got: u64 },

    /// A term where a condition decides structure.
    Decides(Tag),

    /// A term where an operation needs a static value:
    /// the operation, what it needs and what came.
    Needs {
        op: &'static str,
        what: &'static str,
        got: Tag,
    },

    /// A term as a map key or a set member.
    Key(Tag),

    /// A vector read at a witness index.
    WitnessIndex(Tag),

    /// A vector read at a fixed index whose elements differ in shape.
    Ragged,

    /// A `recur`, `publish`, `assert` or `assert=` under a witness condition.
    UnderWitness(&'static str),

    /// Witness op that checks its operands, under witness condition, by name.
    CheckedUnderWitness(&'static str),

    /// A call of a table function under a witness
    /// condition, by the function's namespace and name.
    WitnessCall(Sym, Sym),

    /// A call of one table function in both arms of a witness `if`.
    BothArms(Sym, Sym),

    /// A `publish` of a value the verifier computes, by its phase.
    Known(Phase),

    /// A `commit` of a static value.
    StaticCommit,

    /// A witness integer no width reaches, by the binding that holds it.
    OpenWidth(Option<Sym>),

    /// A value the source computes as an exact integer,
    /// which the circuit would compute at this type.
    Exact { ty: Tag, start: Option<Span> },

    /// A `hint` no constraint reads.
    UnreadHint,

    /// A `hint` whose form carries no `^:unsafe`.
    UnmarkedHint,

    /// A `^:unsafe` on a form other than `hint`.
    StrayUnsafe,

    /// A loop binding whose shape changes between iterations.
    Grows(Option<Sym>),

    /// A loop binding with no type that holds values of this type,
    /// whose start or a `recur` value is a static integer.
    UntypedState(Option<Sym>, Tag),

    /// A loop whose every arm recurs.
    NoExit,

    /// The arms of a selecting `if`, of two shapes.
    ArmShapes,

    /// A static integer arm of a selecting `if`
    /// beside an arm of this type.
    UntypedArm(Tag),

    /// A `hint` under a witness condition.
    HintUnderWitness,

    /// A `hint` of a static integer.
    IntegerHint,

    /// A static integer item of a column `nth`, `get` or a call
    /// reads at a fixed index, beside items of this type.
    UntypedItem(&'static str, Tag),

    /// A value with no circuit form in an arm of a selecting `if`.
    Unselectable(Tag),

    /// A `recur` to a function that carries a term or leaves a selecting `if`.
    FnRecur,
}

impl From<fill::Error> for Fault {
    fn from(error: fill::Error) -> Self {
        match error {
            fill::Error::Rows => Self::TableRows,
            fill::Error::Trace => Self::Trace,
            fill::Error::Miscount => Self::Miscount("call"),
            fill::Error::Inputs { expected, got } => Self::Length {
                expected: u64::from(expected),
                got: u64::from(got),
            },
            fill::Error::NoRows => Self::NoRows,
            fill::Error::Wide { width } => Self::SecretDoesNotFit {
                into: Tag::Word(width),
            },
            fill::Error::Mount { table } => Self::MountRows(table),
            fill::Error::Narrowing => Self::Lowering("as"),
            fill::Error::Unhooked { table } => Self::Unhooked(table),
            fill::Error::Unanswered { table } => Self::Unanswered(table),
            fill::Error::Tables { table } => Self::NativeTables(table),
            fill::Error::Hook { table, error } => Self::NativeHook { table, error },
        }
    }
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
        Fault::Unrequired(sym) => format!(
            "`{}` is loaded, and this namespace does not require it",
            name(sym)
        ),
        Fault::Private(ns, sym) => {
            format!("`{}/{}` is private to `{}`", name(ns), name(sym), name(ns))
        }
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
        Fault::Nested(form) => format!(
            "`{}` defines a var only at the top level of a namespace",
            name(form)
        ),
        Fault::TailRecur => String::from("`recur` must be the last step of a `loop` or a `fn`"),
        Fault::RecurArity { expected, got } => {
            format!(
                "`recur` takes {} here, got {got}",
                counted(expected.into(), "value")
            )
        }
        Fault::Unquote => String::from("`~` and `~@` work only inside a syntax quote"),
        Fault::NestedQuote => String::from("syntax quote inside another is not supported"),
        Fault::NotData(tag) => format!(
            "macro expanded to {}, which is not Heka data",
            describe(interp, tag)
        ),
        Fault::Unprintable(tag) => format!("{} has no printed form", describe(interp, tag)),
        Fault::Qualified(sym) => format!(
            "`{}` is qualified, and a local name has no namespace",
            name(sym)
        ),
        Fault::Ascii(sym) => format!(
            "`{}` cannot name a definition: a definition's qualified name enters bus ids, \
             which take printable ASCII only",
            name(sym)
        ),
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
        Fault::Nesting(limit) => {
            format!("forms nest deeper than {limit} levels once their macros expand")
        }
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
        Fault::TableParameter(sym) => format!(
            "parameter `{}` of table must be typed: tables take their arguments over the bus",
            name(sym)
        ),
        Fault::TripChanges => String::from(
            "loop in another loop's body runs different numbers of rows from one row to the next",
        ),
        Fault::UnrollTrip(count) => {
            format!("loop unrolled by {count} runs a trip count that is no multiple of {count}")
        }
        Fault::UnrollNested => String::from(
            "loop runs on rows inside an unrolled loop's body: an unrolled loop holds no loop",
        ),
        Fault::UnrollPaths(count) => format!(
            "loop unrolled by {count} takes more than {MAX_PATHS} paths through its copies, \
             each one its own gate and transitions"
        ),
        Fault::SliceWitness => String::from(
            "loop with no witness binding computes witness values: type one of its bindings to give it rows",
        ),
        Fault::SliceEffect => String::from(
            "effect or table call in loop with no witness binding: type one of its bindings to give it rows",
        ),
        Fault::FixedAssertion => String::from("assertion of fixed value fails at compile time"),
        Fault::TableRows => String::from("table outgrows 2^31 rows"),
        Fault::Lowering(op) => format!("`{op}` has no constraint form on these operand types"),
        Fault::Miscount(op) => {
            format!("internal: entry of `{op}` counts its arguments other than its node does")
        }
        Fault::Faces(op) => format!("internal: entry of `{op}` refuses the faces layout planned"),
        Fault::Degree(degree) => format!(
            "internal: constraint of degree {degree} passes the budget of {BUDGET} layout plans for"
        ),
        Fault::Budget {
            bytes,
            budget,
            cuts: 0,
        } => format!("table takes {bytes} bytes per row, past its `:budget` of {budget}"),
        Fault::Budget {
            bytes,
            budget,
            cuts,
        } => format!(
            "table takes {bytes} bytes per row, past its `:budget` of {budget}, with cuts in \
             {cuts} of its values, fewer under a higher `:terms-per-cell`"
        ),
        Fault::Rust(what) => format!("{what} has no Rust form for `hkc build` to print"),
        Fault::RustName(sym) => format!(
            "`{}` has no Rust name: `hkc build` takes letters, digits, `-` and `_` \
             with no digit first, a record name opening with a letter, \
             and refuses `_`, `self`, `super` and `crate`",
            name(sym)
        ),
        Fault::RustClash(sym) => format!(
            "`{}` prints as a Rust name another name of the emitted file takes",
            name(sym)
        ),
        Fault::Circuit(error) => format!("hekate refuses the circuit: {error}"),
        Fault::Unplaced(reader) => {
            format!("internal: layout placed no column for the value `{reader}` reads")
        }
        Fault::Unready(reader) => {
            format!("internal: schedule placed no row for the value `{reader}` reads")
        }
        Fault::Reused => {
            String::from("internal: layout reads column whole that one value does not fill alone")
        }
        Fault::Rows => {
            String::from("internal: fixed column fills rows out of order or past their block")
        }
        Fault::Trace => String::from("internal: witness writes cell outside its trace"),
        Fault::NoRows => String::from("internal: main table has no rows"),
        Fault::MountRows(table) => {
            format!("internal: mounted table {table} and its host differ in height")
        }
        Fault::Unhooked(table) => format!("internal: native table {table} has no hooks"),
        Fault::Unanswered(table) => {
            format!("internal: native table {table} has blocks no call answers")
        }
        Fault::NativeTables(table) => format!(
            "internal: native table {table} fills other count of traces than its native's tables"
        ),
        Fault::NativeHook { table, error } => {
            format!("internal: hooks of native table {table} refuse: {error}")
        }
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
        Fault::Progress(what) => format!("internal: no {what} in progress"),
        Fault::Statics { expected, got } => format!(
            "circuit takes {}, got {got}",
            counted(expected, "static argument")
        ),
        Fault::Decides(tag) => format!(
            "condition that decides structure must be static, got {}",
            describe(interp, tag)
        ),
        Fault::Needs { op, what, got } => {
            format!(
                "`{op}` needs a static {what}, got {}",
                describe(interp, got)
            )
        }
        Fault::Key(tag) => format!(
            "map keys and set members must be static, got {}",
            describe(interp, tag)
        ),
        Fault::WitnessIndex(tag) => format!(
            "vector index must be static or fixed, got {}: secret indexing goes through RAM",
            describe(interp, tag)
        ),
        Fault::Ragged => String::from("elements of a vector read at a fixed index differ in shape"),
        Fault::UnderWitness(op) => format!(
            "`{op}` under a witness condition: a secret would decide the circuit's structure"
        ),
        Fault::CheckedUnderWitness(op) => {
            let remedy = match op {
                "+" | "inc" => "use `+%` or compute it before the `if`",
                "-" | "dec" => "use `-%` or compute it before the `if`",
                "*" => "use `*%` or compute it before the `if`",
                _ => "compute it before the `if`",
            };

            format!(
                "`{op}` under a witness condition: the circuit computes both arms, and its check \
                 would hold in the arm the condition skips; {remedy}"
            )
        }
        Fault::WitnessCall(ns, sym) => format!(
            "call of `{}/{}` under a witness condition: a secret would decide which rows call it",
            name(ns),
            name(sym)
        ),
        Fault::BothArms(ns, sym) => format!(
            "both arms of a witness `if` call `{}/{}`, doubling its table: \
             select the arguments, then call once",
            name(ns),
            name(sym)
        ),
        Fault::Known(phase) => format!(
            "`publish` takes a witness value, got a {} one: the verifier knows it already",
            phase.word()
        ),
        Fault::StaticCommit => {
            String::from("`commit` takes a fixed or witness value, got a static one")
        }
        Fault::OpenWidth(Some(sym)) => {
            format!(
                "width of `{}` cannot be inferred: give it a type",
                name(sym)
            )
        }
        Fault::OpenWidth(None) => {
            String::from("width of this value cannot be inferred: give it a type")
        }
        Fault::Exact { ty, .. } => {
            let ty = type_word(interp, ty);

            format!(
                "source computes this integer exactly, and the circuit would compute it \
                 as {ty}: give the integer its type where it starts, `(as {ty} ...)`"
            )
        }
        Fault::UnreadHint => String::from("no constraint reads this `hint`"),
        Fault::UnmarkedHint => String::from(
            "`hint` leaves its value to the prover: mark the form `^:unsafe (hint ...)`, \
             or compute the value through a primitive that fixes it",
        ),
        Fault::StrayUnsafe => String::from("`^:unsafe` marks a `hint` form and nothing else"),
        Fault::Grows(Some(sym)) => format!(
            "loop binding `{}` changes shape between iterations: \
             build it with `reduce` over a static range",
            name(sym)
        ),
        Fault::Grows(None) => String::from(
            "loop binding changes shape between iterations: \
             build it with `reduce` over a static range",
        ),
        Fault::NoExit => String::from("loop never exits: every arm of its body recurs"),
        Fault::ArmShapes => String::from("arms of a selecting `if` differ in shape"),
        Fault::UntypedArm(tag) => {
            let ty = type_word(interp, tag);

            format!(
                "selecting `if` joins a static integer arm to a {ty} one: \
                 give the integer its type, `(as {ty} ...)`"
            )
        }
        Fault::HintUnderWitness => String::from(
            "`hint` under a witness condition: take the hint before the `if`, `(hint (if c a b))`",
        ),
        Fault::IntegerHint => String::from(
            "`hint` takes words and field elements: give the static integer its type with `as`",
        ),
        Fault::UntypedItem(op, tag) => {
            let ty = type_word(interp, tag);

            format!(
                "`{op}` reads a fixed index of items joining a static integer to {ty}: \
                 give the integer its type, `(as {ty} ...)`"
            )
        }
        Fault::UntypedState(sym, tag) => {
            let ty = type_word(interp, tag);
            let binding = match sym {
                Some(sym) => format!("loop binding `{}`", name(sym)),
                None => String::from("loop binding"),
            };

            format!(
                "{binding} joins a static integer to {ty}: give the integer its type, \
                 `(as {ty} ...)`"
            )
        }
        Fault::Unselectable(tag) => format!(
            "selecting `if` cannot choose {}: its arms hold bits, words, \
             field elements and their collections",
            describe(interp, tag)
        ),
        Fault::FnRecur => String::from(
            "`recur` to a function from a selecting `if` or with a witness or fixed value: \
             write the recursion as a `loop`",
        ),
    }
}

fn describe(interp: &Interpreter, tag: Tag) -> String {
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

fn type_word(interp: &Interpreter, tag: Tag) -> String {
    match tag {
        Tag::Word(width) => uint_name(width).into_owned(),
        Tag::Field(tower) => String::from(tower.name()),
        Tag::Record(ns, name) => format!("{}/{}", interp.forest.name(ns), interp.forest.name(name)),
        _ => describe(interp, tag),
    }
}

fn counted(count: u64, noun: &str) -> String {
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
