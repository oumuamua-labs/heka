// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::eval::Interpreter;
use crate::eval::analyze::macro_head;
use crate::eval::check;
use crate::eval::data;
use crate::eval::fault::{self, Fault, Result, Tag};
use crate::eval::machine::{Expander, expander, rewrite};
use crate::eval::native;
use crate::eval::term::{Op, Scalar, Term};
use crate::eval::types::decimal;
use crate::eval::value::{Function, Kind, Repr, Symbol, Text, Value, Word};
use crate::source::Span;
use crate::syntax::forest::{Datum, valid_name};

use super::arith::equal;
use super::{Builtin, Driver, Step, argument, vector};

pub(super) static BUILTINS: &[Builtin] = &[
    Builtin::pure("str", 0, None, string),
    Builtin::pure("symbol", 1, Some(2), symbol),
    Builtin::pure("keyword", 1, Some(2), keyword),
    Builtin::pure("name", 1, Some(1), name),
    Builtin::pure("utf8", 1, Some(1), utf8),
    Builtin::pure("hex", 1, Some(1), hex),
    Builtin::effect("gensym", 0, Some(1), gensym),
    Builtin::expansion("macroexpand-1", macroexpand_1),
    Builtin::expansion("macroexpand", macroexpand),
    Builtin::pure("nil?", 1, Some(1), is_nil),
    Builtin::pure("some?", 1, Some(1), is_some),
    Builtin::pure("true?", 1, Some(1), is_true),
    Builtin::pure("false?", 1, Some(1), is_false),
    Builtin::pure("int?", 1, Some(1), is_int),
    Builtin::pure("word?", 1, Some(1), is_word),
    Builtin::pure("field?", 1, Some(1), is_field),
    Builtin::pure("string?", 1, Some(1), is_string),
    Builtin::pure("keyword?", 1, Some(1), is_keyword),
    Builtin::pure("symbol?", 1, Some(1), is_symbol),
    Builtin::pure("list?", 1, Some(1), is_list),
    Builtin::pure("seq?", 1, Some(1), is_list),
    Builtin::pure("vector?", 1, Some(1), is_vector),
    Builtin::pure("map?", 1, Some(1), is_map),
    Builtin::pure("set?", 1, Some(1), is_set),
    Builtin::pure("sequential?", 1, Some(1), is_sequential),
    Builtin::pure("coll?", 1, Some(1), is_coll),
    Builtin::pure("fn?", 1, Some(1), is_fn),
    Builtin::pure("type?", 1, Some(1), is_type),
    Builtin::pure("record?", 1, Some(1), is_record),
    Builtin::effect("assert", 1, Some(2), assert),
    Builtin::effect("assert=", 2, Some(2), assert_equal),
    Builtin::effect("publish", 1, Some(1), publish),
    Builtin::effect("commit", 1, Some(1), commit),
    Builtin::pure("native", 3, Some(3), native),
];

/// A `macroexpand` or `macroexpand-1`
/// between the calls of the macros it expands.
pub(crate) struct Expanding {
    datum: Datum,
    original: Value,
    once: bool,
    expanded: bool,
    span: Span,
}

impl Expanding {
    pub(super) fn resume(mut self, interp: &mut Interpreter, expansion: Value) -> Result<Step> {
        self.datum = data::datum(interp, &expansion, self.span)?;
        self.expanded = true;

        self.next(interp)
    }

    fn begin(interp: &mut Interpreter, form: &Value, once: bool, span: Span) -> Result<Step> {
        let op = match once {
            true => "macroexpand-1",
            false => "macroexpand",
        };

        let datum = data::datum(interp, form, span).map_err(|error| match error.fault {
            Fault::NotData(got) => Fault::Argument {
                op,
                expected: "Heka data",
                got,
            }
            .into(),
            Fault::Syntax(syntax) => Fault::Unreadable(Tag::of(form), syntax).into(),
            _ => error,
        })?;

        let expanding = Self {
            datum,
            original: form.clone(),
            once,
            expanded: false,
            span,
        };

        expanding.next(interp)
    }

    fn next(mut self, interp: &mut Interpreter) -> Result<Step> {
        loop {
            let head = match self.once && self.expanded {
                true => None,
                false => macro_head(interp, self.datum)?,
            };

            let Some(var) = head else {
                let value = match self.expanded {
                    true => data::value(interp, self.datum)?,
                    false => self.original,
                };

                return Ok(Step::Done(value));
            };

            interp.charge(1)?;

            match expander(interp, var, self.span)? {
                Expander::Rust(expand) => {
                    self.datum = rewrite(interp, expand, self.datum, self.span)?;
                    self.expanded = true;
                }
                Expander::Heka(f) => {
                    let args = data::arguments(interp, self.datum, self.span)?;
                    let argc = args.len();

                    interp.stack.extend(args);

                    return Ok(Step::Call(f, argc, Driver::Expand(self)));
                }
            }
        }
    }
}

/// Returns its argument, which the prover computes
/// for the circuit; a check makes it witness terms.
pub(super) fn hint(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    match interp.check.is_some() {
        true => check::ops::hint(interp, &args[0], span),
        false => {
            interp.hinted.push(args[0].clone());

            Ok(args[0].clone())
        }
    }
}

fn string(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let mut text = String::new();
    for arg in args {
        match (&arg.0, arg.word()) {
            (Repr::Nil, _) => {}
            (Repr::Str(part), _) => text.push_str(part),
            (Repr::Keyword(name), _) => {
                text.push(':');
                text.push_str(interp.forest.name(*name));
            }
            (Repr::Symbol(symbol), _) => text.push_str(interp.forest.name(symbol.name)),
            (Repr::Int(int), _) => text.push_str(&decimal(*int)),
            (_, Some((1, bits))) => text.push_str(match bits {
                1 => "true",
                _ => "false",
            }),
            (_, Some((_, bits))) => text.push_str(&bits.to_string()),
            (_, None) => text.push_str(&data::print(interp, arg)?),
        }

        interp.check_items(text.len())?;
    }

    interp.allocate(text.len())?;

    Ok(Value(Repr::Str(Text::new(&text))))
}

fn symbol(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let name = match args.get(1) {
        Some(local) => qualified("symbol", &args[0], local)?,
        None => match &args[0].0 {
            Repr::Symbol(_) => return Ok(args[0].clone()),
            Repr::Str(text) => text.to_string(),
            Repr::Keyword(name) => interp.forest.name(*name).to_owned(),
            _ => return Err(argument("symbol", "string, keyword or symbol", &args[0])),
        },
    };

    if !valid_name(&name) || matches!(name.as_str(), "nil" | "true" | "false") {
        return Err(argument(
            "symbol",
            "name that reads back as a symbol",
            &args[args.len() - 1],
        ));
    }

    let sym = interp.intern(&name)?;

    Ok(Value(Repr::Symbol(Symbol::plain(sym))))
}

fn keyword(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let name = match args.get(1) {
        Some(local) => qualified("keyword", &args[0], local)?,
        None => match &args[0].0 {
            Repr::Keyword(_) => return Ok(args[0].clone()),
            Repr::Str(text) => text.to_string(),
            Repr::Symbol(symbol) => interp.forest.name(symbol.name).to_owned(),
            _ => return Err(argument("keyword", "string, keyword or symbol", &args[0])),
        },
    };

    if !valid_name(&name) {
        return Err(argument(
            "keyword",
            "name that reads back as a keyword",
            &args[args.len() - 1],
        ));
    }

    let sym = interp.intern(&name)?;

    Ok(Value(Repr::Keyword(sym)))
}

fn name(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let full = match &args[0].0 {
        Repr::Str(_) => return Ok(args[0].clone()),
        Repr::Keyword(name) => interp.forest.name(*name),
        Repr::Symbol(symbol) => interp.forest.name(symbol.name),
        _ => return Err(argument("name", "string, keyword or symbol", &args[0])),
    };

    let local = match full.split_once('/') {
        Some((ns, local)) if !ns.is_empty() && !local.is_empty() => local,
        _ => full,
    };

    Ok(Value(Repr::Str(Text::new(local))))
}

fn utf8(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    match &args[0].0 {
        Repr::Str(text) => byte_vector(interp, text.bytes()),
        _ => Err(argument("utf8", "string", &args[0])),
    }
}

fn hex(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let Repr::Str(text) = &args[0].0 else {
        return Err(argument("hex", "string", &args[0]));
    };

    let mut digits = Vec::with_capacity(text.len());
    for (offset, found) in text.chars().enumerate() {
        let Some(digit) = found.to_digit(16) else {
            return Err(Fault::HexDigit {
                found,
                offset: offset as u64,
            }
            .into());
        };

        digits.push(digit as u8);
    }

    if digits.len() % 2 == 1 {
        return Err(Fault::HexCount(digits.len() as u64).into());
    }

    byte_vector(
        interp,
        digits.chunks(2).map(|pair| (pair[0] << 4) | pair[1]),
    )
}

fn byte_vector(interp: &mut Interpreter, bytes: impl Iterator<Item = u8>) -> Result<Value> {
    let items = bytes
        .map(|byte| Value(Repr::Word(Word::new(8, u64::from(byte)))))
        .collect();

    vector(interp, items)
}

fn gensym(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let prefix: &str = match args.first() {
        None => "G__",
        Some(Value(Repr::Str(prefix))) if valid_name(prefix) => prefix,
        Some(other) => return Err(argument("gensym", "prefix a symbol can start with", other)),
    };

    interp.gensyms += 1;

    let name = format!("{prefix}{}", interp.gensyms);

    if !valid_name(&name) {
        return Err(argument(
            "gensym",
            "prefix a symbol can start with",
            &args[0],
        ));
    }

    let sym = interp.intern(&name)?;

    Ok(Value(Repr::Symbol(Symbol::plain(sym))))
}

fn macroexpand_1(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Step> {
    Expanding::begin(interp, &args[0], true, span)
}

fn macroexpand(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Step> {
    Expanding::begin(interp, &args[0], false, span)
}

fn assert(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    check::exposed(interp, Fault::UnderWitness("assert"))?;

    let message = match args.get(1) {
        None => None,
        Some(Value(Repr::Str(text))) => Some(text),
        Some(other) => return Err(argument("assert", "string message", other)),
    };

    match (args[0].word(), args[0].term()) {
        (Some((1, 1)), _) => Ok(Value::NIL),
        (Some((1, _)), _) => {
            interp.detail.extend(message.map(|text| text.to_string()));

            Err(Fault::Assertion.into())
        }
        (
            _,
            Some(
                term @ Term {
                    ty: Scalar::Word(1),
                    ..
                },
            ),
        ) => {
            check::ops::sink(interp, term, span)?;

            Ok(Value::NIL)
        }
        _ => Err(argument("assert", "bit", &args[0])),
    }
}

fn assert_equal(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    check::exposed(interp, Fault::UnderWitness("assert="))?;

    let same = equal(interp, &args[0], &args[1], span)?;

    match (same.word(), same.term()) {
        (Some((1, 1)), _) => Ok(Value::NIL),
        (_, Some(term)) => {
            check::ops::sink(interp, term, span)?;

            Ok(Value::NIL)
        }
        _ => {
            let left = shown(interp, &args[0]);
            let right = shown(interp, &args[1]);

            interp.detail.push(format!("left:  {left}"));
            interp.detail.push(format!("right: {right}"));

            Err(Fault::NotEqual.into())
        }
    }
}

fn publish(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    if interp.check.is_some() {
        return check::ops::publish(interp, &args[0], span);
    }

    let Some(published) = interp.published.as_mut() else {
        return Err(Fault::NotPublishing.into());
    };

    published.push(args[0].clone());

    let count = published.len();
    interp.check_items(count)?;

    Ok(args[0].clone())
}

/// Returns its argument, which the circuit holds
/// in columns; a check makes it committed terms.
fn commit(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    match interp.check.is_some() {
        true => check::ops::commit(interp, &args[0], span),
        false => Ok(args[0].clone()),
    }
}

/// Returns the function `defnative` binds, the linked native
/// at its Rust path symbol on its parameter and result types.
fn native(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let Repr::Symbol(path) = &args[0].0 else {
        return Err(argument("native", "symbol of a Rust path", &args[0]));
    };

    let Repr::Vector(params) = &args[1].0 else {
        return Err(argument("native", "vector of parameter types", &args[1]));
    };

    let bound = native::bind(interp, path.name, params.clone(), args[2].clone())?;

    Ok(Value::func(Function::Native(bound)))
}

fn is_true(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    match args[0].term() {
        Some(Term {
            ty: Scalar::Word(1),
            ..
        }) => Ok(args[0].clone()),
        _ => Ok(Value::bit(args[0].word() == Some((1, 1)))),
    }
}

fn is_false(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    match args[0].term() {
        Some(
            term @ Term {
                ty: Scalar::Word(1),
                ..
            },
        ) => check::derived(interp, Op::Prim("not"), term.ty, span, &[&args[0]]),
        _ => Ok(Value::bit(args[0].word() == Some((1, 0)))),
    }
}

fn qualified(op: &'static str, ns: &Value, name: &Value) -> Result<String> {
    let Repr::Str(local) = &name.0 else {
        return Err(argument(op, "string name", name));
    };

    match &ns.0 {
        Repr::Nil => Ok(local.to_string()),
        Repr::Str(ns) => Ok(format!("{ns}/{local}")),
        _ => Err(argument(op, "string namespace or nil", ns)),
    }
}

fn shown(interp: &Interpreter, value: &Value) -> String {
    data::print(interp, value).unwrap_or_else(|error| fault::message(interp, error.fault))
}

macro_rules! predicates {
    ($($function:ident($value:ident) => $test:expr;)*) => {
        $(
            fn $function(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
                let $value = &args[0];

                Ok(Value::bit($test))
            }
        )*
    };
}

predicates! {
    is_nil(value) => value.is_nil();
    is_some(value) => !value.is_nil();
    is_int(value) => value.kind() == Some(Kind::Int);
    is_word(value) => matches!(value.kind(), Some(Kind::Word(_)));
    is_field(value) => matches!(value.kind(), Some(Kind::Field(_)));
    is_string(value) => matches!(value.0, Repr::Str(_));
    is_keyword(value) => matches!(value.0, Repr::Keyword(_));
    is_symbol(value) => matches!(value.0, Repr::Symbol(_));
    is_list(value) => matches!(value.0, Repr::List(_));
    is_vector(value) => matches!(value.0, Repr::Vector(_));
    is_map(value) => matches!(value.0, Repr::Map(_));
    is_set(value) => matches!(value.0, Repr::Set(_));
    is_sequential(value) => matches!(value.0, Repr::List(_) | Repr::Vector(_));
    is_coll(value) => matches!(
        value.0,
        Repr::List(_) | Repr::Vector(_) | Repr::Map(_) | Repr::Set(_)
    );
    is_fn(value) => matches!(value.0, Repr::Fn(_));
    is_type(value) => matches!(value.0, Repr::Type(_));
    is_record(value) => matches!(value.0, Repr::Record(_));
}
