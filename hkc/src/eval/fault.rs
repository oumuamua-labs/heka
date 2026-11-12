// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::diag::Diagnostic;
use crate::source::Span;
use crate::syntax::SyntaxError;
use crate::syntax::forest::{MAX_DEPTH, Sym};

use super::Interpreter;
use super::types::{decimal, uint_name};
use super::value::{Repr, Static, Tower, Value};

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

    /// A static integer outside the range of a type.
    DoesNotFit { value: Static, into: Tag },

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

    if let Some(span) = error.span {
        for detail in &interp.detail {
            diagnostic = diagnostic.with_note(span, detail.clone());
        }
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
        Fault::DoesNotFit { value, into } => {
            format!(
                "{} does not fit {}",
                decimal(value),
                type_word(interp, into)
            )
        }
        Fault::Narrowing { from, into } => format!(
            "{} does not fit {}: take its bits with `slice`",
            type_word(interp, from),
            type_word(interp, into)
        ),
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
    }
}

fn type_word(interp: &Interpreter, tag: Tag) -> String {
    match tag {
        Tag::Word(width) => uint_name(width),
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
