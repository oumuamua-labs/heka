// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use core::cmp::Ordering;
use std::rc::Rc;

use heka_rt::divide;

use crate::eval::Interpreter;
use crate::eval::check;
use crate::eval::fault::{Error, Fault, Result};
use crate::eval::term::{Op, Scalar, Term};
use crate::eval::types;
use crate::eval::value::{Kind, Map, Pair, Repr, Static, Value, Word, key_eq, pair};
use crate::source::Span;

use super::{Builtin, argument, index};

pub(super) static BUILTINS: &[Builtin] = &[
    Builtin::pure("+", 0, None, plus),
    Builtin::pure("-", 1, None, minus),
    Builtin::pure("*", 0, None, times),
    Builtin::pure("+%", 0, None, plus_wrapping),
    Builtin::pure("-%", 1, None, minus_wrapping),
    Builtin::pure("*%", 0, None, times_wrapping),
    Builtin::pure("/", 1, None, divide),
    Builtin::pure("quot", 2, Some(2), quot),
    Builtin::pure("rem", 2, Some(2), rem),
    Builtin::pure("mod", 2, Some(2), modulo),
    Builtin::pure("inc", 1, Some(1), inc),
    Builtin::pure("dec", 1, Some(1), dec),
    Builtin::pure("max", 1, None, max),
    Builtin::pure("min", 1, None, min),
    Builtin::pure("inv", 1, Some(1), inv),
    Builtin::pure("sqrt", 1, Some(1), sqrt),
    Builtin::pure("=", 1, None, equals),
    Builtin::pure("not=", 1, None, differs),
    Builtin::pure("<", 1, None, below),
    Builtin::pure(">", 1, None, above),
    Builtin::pure("<=", 1, None, at_most),
    Builtin::pure(">=", 1, None, at_least),
    Builtin::pure("xor", 1, None, xor),
    Builtin::pure("and", 1, None, and),
    Builtin::pure("or", 1, None, or),
    Builtin::pure("not", 1, Some(1), not),
    Builtin::pure("bit-xor", 2, None, bit_xor),
    Builtin::pure("bit-and", 2, None, bit_and),
    Builtin::pure("bit-or", 2, None, bit_or),
    Builtin::pure("shl", 2, Some(2), shl),
    Builtin::pure("shr", 2, Some(2), shr),
    Builtin::pure("bit-shift-left", 2, Some(2), bit_shift_left),
    Builtin::pure("bit-shift-right", 2, Some(2), bit_shift_right),
    Builtin::pure("rotl", 2, Some(2), rotl),
    Builtin::pure("rotr", 2, Some(2), rotr),
    Builtin::pure("bits", 1, Some(1), bits),
    Builtin::pure("slice", 3, Some(3), slice),
    Builtin::pure("u", 1, Some(1), uint),
    Builtin::pure("as", 2, Some(2), cast),
    Builtin::pure("words", 1, Some(1), words),
];

#[derive(Clone, Copy)]
enum Arith {
    Add,
    Sub,
    Mul,
    AddWrapping,
    SubWrapping,
    MulWrapping,
    Div,
    Quot,
    Rem,
    Mod,
    Max,
    Min,
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy)]
enum Direction {
    Left,
    Right,
}

/// Compares two values as `=` does: a static integer takes
/// the type of the sized value it meets, collections compare
/// item by item, and sized values of two types are an error.
pub(super) fn equal(interp: &mut Interpreter, a: &Value, b: &Value, span: Span) -> Result<Value> {
    interp.charge(1)?;

    match (&a.0, &b.0) {
        _ if a.kind().is_some() && b.kind().is_some() => match pair("=", a, b)? {
            Pair::Terms(_) if a.term() == b.term() => Ok(Value::bit(true)),
            Pair::Terms(kind) => check::ops::compare(interp, "=", kind, a, b, span),
            known => Ok(Value::bit(known.equal() == Some(true))),
        },
        _ if a.term().is_some() || b.term().is_some() => Ok(Value::bit(false)),
        (Repr::List(x) | Repr::Vector(x), Repr::List(y) | Repr::Vector(y)) => match x.same(y) {
            true => Ok(Value::bit(true)),
            false => all_equal(interp, x.items(), y.items(), span),
        },
        (Repr::Map(x), Repr::Map(y)) => {
            if x.same(y) {
                return Ok(Value::bit(true));
            }

            if x.entries().len() != y.entries().len() {
                return Ok(Value::bit(false));
            }

            let forward = within(interp, x, y, span)?;

            if forward.word() == Some((1, 0)) {
                return Ok(forward);
            }

            let backward = within(interp, y, x, span)?;

            both(interp, forward, backward, span)
        }
        (Repr::Record(x), Repr::Record(y)) => {
            match (Rc::ptr_eq(x, y), Rc::ptr_eq(x.ty(), y.ty())) {
                (true, _) => Ok(Value::bit(true)),
                (false, true) => all_equal(interp, x.fields(), y.fields(), span),
                (false, false) => Ok(Value::bit(false)),
            }
        }
        _ => Ok(Value::bit(key_eq(a, b, &mut interp.meter)?)),
    }
}

fn plus(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    match args {
        [] => Ok(Value::int(Static::ZERO)),
        _ => fold(interp, "+", Arith::Add, args, span),
    }
}

fn minus(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    match args {
        [value] => negate(interp, "-", value, false, span),
        _ => fold(interp, "-", Arith::Sub, args, span),
    }
}

fn times(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    match args {
        [] => Ok(one()),
        _ => fold(interp, "*", Arith::Mul, args, span),
    }
}

fn plus_wrapping(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    match args {
        [] => Ok(Value::int(Static::ZERO)),
        _ => fold(interp, "+%", Arith::AddWrapping, args, span),
    }
}

fn minus_wrapping(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    match args {
        [value] => negate(interp, "-%", value, true, span),
        _ => fold(interp, "-%", Arith::SubWrapping, args, span),
    }
}

fn times_wrapping(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    match args {
        [] => Ok(one()),
        _ => fold(interp, "*%", Arith::MulWrapping, args, span),
    }
}

fn divide(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    match args {
        [value] => invert(interp, "/", value, span),
        _ => fold(interp, "/", Arith::Div, args, span),
    }
}

fn quot(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    arith(interp, "quot", Arith::Quot, &args[0], &args[1], span)
}

fn rem(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    arith(interp, "rem", Arith::Rem, &args[0], &args[1], span)
}

fn modulo(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    arith(interp, "mod", Arith::Mod, &args[0], &args[1], span)
}

fn inc(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    arith(interp, "inc", Arith::Add, &args[0], &one(), span)
}

fn dec(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    arith(interp, "dec", Arith::Sub, &args[0], &one(), span)
}

fn max(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    fold(interp, "max", Arith::Max, args, span)
}

fn min(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    fold(interp, "min", Arith::Min, args, span)
}

fn inv(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    invert(interp, "inv", &args[0], span)
}

fn sqrt(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    let value = &args[0];
    match &value.0 {
        Repr::Field(field) => Ok(Value(Repr::Field(field.root()))),
        Repr::Term(
            term @ Term {
                ty: Scalar::Field(_),
                ..
            },
        ) => check::derived(interp, Op::Prim("sqrt"), term.ty, span, &[value]),
        _ => Err(argument("sqrt", "field element", value)),
    }
}

fn equals(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    chain(interp, args, span, equal)
}

fn differs(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    let same = chain(interp, args, span, equal)?;

    complement(interp, &same, span)
}

fn below(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    chain(interp, args, span, |interp, a, b, span| {
        order(interp, "<", a, b, span, Ordering::is_lt)
    })
}

fn above(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    chain(interp, args, span, |interp, a, b, span| {
        order(interp, ">", a, b, span, Ordering::is_gt)
    })
}

fn at_most(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    chain(interp, args, span, |interp, a, b, span| {
        order(interp, "<=", a, b, span, Ordering::is_le)
    })
}

fn at_least(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    chain(interp, args, span, |interp, a, b, span| {
        order(interp, ">=", a, b, span, Ordering::is_ge)
    })
}

fn xor(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    fold(interp, "xor", Arith::Xor, args, span)
}

fn and(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    fold(interp, "and", Arith::And, args, span)
}

fn or(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    fold(interp, "or", Arith::Or, args, span)
}

fn not(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    complement(interp, &args[0], span)
}

fn bit_xor(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    fold(interp, "bit-xor", Arith::Xor, args, span)
}

fn bit_and(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    fold(interp, "bit-and", Arith::And, args, span)
}

fn bit_or(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    fold(interp, "bit-or", Arith::Or, args, span)
}

fn shl(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    shift(interp, "shl", Direction::Left, &args[0], &args[1], span)
}

fn shr(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    shift(interp, "shr", Direction::Right, &args[0], &args[1], span)
}

fn bit_shift_left(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    shift(
        interp,
        "bit-shift-left",
        Direction::Left,
        &args[0],
        &args[1],
        span,
    )
}

fn bit_shift_right(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    shift(
        interp,
        "bit-shift-right",
        Direction::Right,
        &args[0],
        &args[1],
        span,
    )
}

fn rotl(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    rotation(interp, "rotl", Direction::Left, &args[0], &args[1], span)
}

fn rotr(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    rotation(interp, "rotr", Direction::Right, &args[0], &args[1], span)
}

fn bits(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    types::bits(interp, &args[0], span)
}

fn slice(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    check::needs(interp, "slice", "bound", &args[1])?;
    check::needs(interp, "slice", "bound", &args[2])?;

    let start = index("slice", &args[1])?;
    let end = index("slice", &args[2])?;

    types::slice(interp, &args[0], start, end, span)
}

fn uint(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    check::needs(interp, "u", "width", &args[0])?;

    match &args[0].0 {
        Repr::Int(width) => types::uint(width),
        _ => Err(argument("u", "static integer", &args[0])),
    }
}

fn cast(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    types::cast(interp, &args[0], args[1].clone(), span)
}

fn words(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    types::words(interp, &args[0], span)
}

fn fold(
    interp: &mut Interpreter,
    name: &'static str,
    op: Arith,
    args: &[Value],
    span: Span,
) -> Result<Value> {
    let Some((first, rest)) = args.split_first() else {
        return Err(Fault::Arity {
            min: 1,
            max: None,
            got: 0,
        }
        .into());
    };

    let mut acc = number(name, first)?;
    for arg in rest {
        acc = arith(interp, name, op, &acc, arg, span)?;
    }

    Ok(acc)
}

fn number(name: &'static str, value: &Value) -> Result<Value> {
    match value.kind() {
        Some(_) => Ok(value.clone()),
        None => Err(argument(name, "numbers", value)),
    }
}

fn arith(
    interp: &mut Interpreter,
    name: &'static str,
    op: Arith,
    a: &Value,
    b: &Value,
    span: Span,
) -> Result<Value> {
    let pair = pair(name, a, b)?;

    match (op, pair) {
        (Arith::Div, Pair::Ints(..) | Pair::Words(..) | Pair::Terms(Kind::Int | Kind::Word(_))) => {
            Err(refused(name, "field elements", pair))
        }
        (
            Arith::Quot
            | Arith::Rem
            | Arith::Mod
            | Arith::Max
            | Arith::Min
            | Arith::And
            | Arith::Or,
            Pair::Fields(..) | Pair::Terms(Kind::Field(_)),
        ) => Err(refused(name, "integers or words", pair)),
        (
            Arith::Quot | Arith::Rem | Arith::Mod | Arith::Div,
            Pair::Ints(..) | Pair::Fields(..) | Pair::Terms(Kind::Int | Kind::Field(_)),
        ) if zero(b) => Err(Fault::DivideByZero.into()),
        (_, Pair::Terms(kind)) => check::ops::binary(interp, name, kind, a, b, span),
        (Arith::Add | Arith::AddWrapping, Pair::Ints(x, y)) => int(name, x.add(y)),
        (Arith::Sub | Arith::SubWrapping, Pair::Ints(x, y)) => int(name, x.sub(y)),
        (Arith::Mul | Arith::MulWrapping, Pair::Ints(x, y)) => int(name, x.mul(y)),
        (Arith::Quot, Pair::Ints(x, y)) => int(name, x.quot(y)),
        (Arith::Rem, Pair::Ints(x, y)) => int(name, x.rem(y)),
        (Arith::Mod, Pair::Ints(x, y)) => int(name, x.modulo(y)),
        (Arith::Max, Pair::Ints(x, y)) => Ok(Value::int(x.max(y))),
        (Arith::Min, Pair::Ints(x, y)) => Ok(Value::int(x.min(y))),
        (Arith::And, Pair::Ints(x, y)) => bitwise(name, x, y, |p, q| p & q),
        (Arith::Or, Pair::Ints(x, y)) => bitwise(name, x, y, |p, q| p | q),
        (Arith::Xor, Pair::Ints(x, y)) => bitwise(name, x, y, |p, q| p ^ q),
        (Arith::Add, Pair::Words(width, x, y)) => checked(name, width, x.checked_add(y), "+%"),
        (Arith::Sub, Pair::Words(width, x, y)) => checked(name, width, x.checked_sub(y), "-%"),
        (Arith::Mul, Pair::Words(width, x, y)) => checked(name, width, x.checked_mul(y), "*%"),
        (Arith::AddWrapping, Pair::Words(width, x, y)) => Ok(word(width, x.wrapping_add(y))),
        (Arith::SubWrapping, Pair::Words(width, x, y)) => Ok(word(width, x.wrapping_sub(y))),
        (Arith::MulWrapping, Pair::Words(width, x, y)) => Ok(word(width, x.wrapping_mul(y))),
        (Arith::Quot, Pair::Words(width, x, y)) => {
            Ok(word(width, divide::words(u16::from(width), x, y).0))
        }
        (Arith::Rem | Arith::Mod, Pair::Words(width, x, y)) => {
            Ok(word(width, divide::words(u16::from(width), x, y).1))
        }
        (Arith::Max, Pair::Words(width, x, y)) => Ok(word(width, x.max(y))),
        (Arith::Min, Pair::Words(width, x, y)) => Ok(word(width, x.min(y))),
        (Arith::And, Pair::Words(width, x, y)) => Ok(word(width, x & y)),
        (Arith::Or, Pair::Words(width, x, y)) => Ok(word(width, x | y)),
        (Arith::Xor, Pair::Words(width, x, y)) => Ok(word(width, x ^ y)),
        (
            Arith::Add | Arith::Sub | Arith::AddWrapping | Arith::SubWrapping | Arith::Xor,
            Pair::Fields(x, y),
        ) => Ok(Value(Repr::Field(x.add(y)))),
        (Arith::Mul | Arith::MulWrapping, Pair::Fields(x, y)) => Ok(Value(Repr::Field(x.mul(y)))),
        (Arith::Div, Pair::Fields(x, y)) => Ok(Value(Repr::Field(x.mul(y.invert())))),
    }
}

fn negate(
    interp: &mut Interpreter,
    name: &'static str,
    value: &Value,
    wrapping: bool,
    span: Span,
) -> Result<Value> {
    match &value.0 {
        Repr::Int(int) => Ok(Value::int(int.neg())),
        Repr::Word(word) if wrapping || word.bits() == 0 => Ok(Value(Repr::Word(Word::new(
            word.width(),
            word.bits().wrapping_neg(),
        )))),
        Repr::Word(word) => Err(Fault::WordRange {
            op: name,
            wrapping: "-%",
            width: word.width(),
        }
        .into()),
        Repr::Field(_)
        | Repr::Term(Term {
            ty: Scalar::Field(_),
            ..
        }) => Ok(value.clone()),
        Repr::Term(term) => check::derived(interp, Op::Prim(name), term.ty, span, &[value]),
        _ => Err(argument(name, "number", value)),
    }
}

fn invert(
    interp: &mut Interpreter,
    name: &'static str,
    value: &Value,
    span: Span,
) -> Result<Value> {
    match &value.0 {
        Repr::Field(field) if field.is_zero() => Err(Fault::DivideByZero.into()),
        Repr::Field(field) => Ok(Value(Repr::Field(field.invert()))),
        Repr::Term(
            term @ Term {
                ty: Scalar::Field(_),
                ..
            },
        ) => check::derived(interp, Op::Prim("inv"), term.ty, span, &[value]),
        _ => Err(argument(name, "field element", value)),
    }
}

fn complement(interp: &mut Interpreter, value: &Value, span: Span) -> Result<Value> {
    match &value.0 {
        Repr::Word(word) => Ok(Value(Repr::Word(Word::new(word.width(), !word.bits())))),
        Repr::Term(
            term @ Term {
                ty: Scalar::Word(_),
                ..
            },
        ) => check::derived(interp, Op::Prim("not"), term.ty, span, &[value]),
        _ => Ok(Value::bit(!value.truth()?)),
    }
}

fn chain(
    interp: &mut Interpreter,
    args: &[Value],
    span: Span,
    mut test: impl FnMut(&mut Interpreter, &Value, &Value, Span) -> Result<Value>,
) -> Result<Value> {
    let mut all = Value::bit(true);
    for window in args.windows(2) {
        if all.word() == Some((1, 0)) {
            break;
        }

        let holds = test(interp, &window[0], &window[1], span)?;

        all = both(interp, all, holds, span)?;
    }

    Ok(all)
}

fn both(interp: &mut Interpreter, a: Value, b: Value, span: Span) -> Result<Value> {
    match (a.word(), b.word()) {
        (Some((1, 0)), _) | (_, Some((1, 0))) => Ok(Value::bit(false)),
        (Some((1, 1)), _) => Ok(b),
        (_, Some((1, 1))) => Ok(a),
        _ => check::ops::binary(interp, "and", Kind::Word(1), &a, &b, span),
    }
}

fn order(
    interp: &mut Interpreter,
    name: &'static str,
    a: &Value,
    b: &Value,
    span: Span,
    holds: fn(Ordering) -> bool,
) -> Result<Value> {
    match pair(name, a, b)? {
        Pair::Ints(x, y) => Ok(Value::bit(holds(x.cmp(&y)))),
        Pair::Words(_, x, y) => Ok(Value::bit(holds(x.cmp(&y)))),
        pair @ (Pair::Fields(..) | Pair::Terms(Kind::Field(_))) => {
            Err(refused(name, "integers or words", pair))
        }
        Pair::Terms(kind) => check::ops::compare(interp, name, kind, a, b, span),
    }
}

fn within(interp: &mut Interpreter, x: &Map, y: &Map, span: Span) -> Result<Value> {
    let mut all = Value::bit(true);
    for (key, value) in x.entries() {
        if all.word() == Some((1, 0)) {
            break;
        }

        let Some(other) = y.get(key, &mut interp.meter)? else {
            return Ok(Value::bit(false));
        };

        let same = equal(interp, value, other, span)?;

        all = both(interp, all, same, span)?;
    }

    Ok(all)
}

fn all_equal(interp: &mut Interpreter, xs: &[Value], ys: &[Value], span: Span) -> Result<Value> {
    if xs.len() != ys.len() {
        return Ok(Value::bit(false));
    }

    let mut all = Value::bit(true);
    for (x, y) in xs.iter().zip(ys) {
        if all.word() == Some((1, 0)) {
            break;
        }

        let same = equal(interp, x, y, span)?;

        all = both(interp, all, same, span)?;
    }

    Ok(all)
}

fn shift(
    interp: &mut Interpreter,
    name: &'static str,
    direction: Direction,
    value: &Value,
    amount: &Value,
    span: Span,
) -> Result<Value> {
    check::needs(interp, name, "amount", amount)?;

    let amount = index(name, amount)?;

    match &value.0 {
        Repr::Word(word) => {
            let bits = match (direction, amount < usize::from(word.width())) {
                (_, false) => 0,
                (Direction::Left, true) => word.bits() << amount,
                (Direction::Right, true) => word.bits() >> amount,
            };

            Ok(Value(Repr::Word(Word::new(word.width(), bits))))
        }
        Repr::Int(int) => {
            let magnitude = int.unsigned().ok_or(Fault::Negative(name))?;
            let room = magnitude.leading_zeros() as usize;

            let bits = match direction {
                Direction::Left if magnitude == 0 => 0,
                Direction::Left if amount < 128 && amount <= room => magnitude << amount,
                Direction::Left => return Err(Fault::Overflow(name).into()),
                Direction::Right if amount >= 128 => 0,
                Direction::Right => magnitude >> amount,
            };

            Ok(Value::int(Static::new(false, bits)))
        }
        Repr::Term(
            term @ Term {
                ty: Scalar::Word(_) | Scalar::Int(_),
                ..
            },
        ) => check::derived(
            interp,
            Op::Prim(name),
            term.ty,
            span,
            &[value, &Value::count(amount)],
        ),
        _ => Err(argument(name, "word or static integer", value)),
    }
}

fn rotation(
    interp: &mut Interpreter,
    name: &'static str,
    direction: Direction,
    value: &Value,
    amount: &Value,
    span: Span,
) -> Result<Value> {
    check::needs(interp, name, "amount", amount)?;

    let amount = index(name, amount)?;

    let word = match &value.0 {
        Repr::Word(word) => *word,
        Repr::Term(
            term @ Term {
                ty: Scalar::Word(_),
                ..
            },
        ) => {
            return check::derived(
                interp,
                Op::Prim(name),
                term.ty,
                span,
                &[value, &Value::count(amount)],
            );
        }
        _ => return Err(argument(name, "word", value)),
    };

    let width = u32::from(word.width());
    let turn = (amount % word.width() as usize) as u32;

    let turn = match direction {
        Direction::Left => turn,
        Direction::Right => (width - turn) % width,
    };

    let bits = match turn {
        0 => word.bits(),
        _ => (word.bits() << turn) | (word.bits() >> (width - turn)),
    };

    Ok(Value(Repr::Word(Word::new(word.width(), bits))))
}

fn int(name: &'static str, value: Option<Static>) -> Result<Value> {
    value
        .map(Value::int)
        .ok_or_else(|| Fault::Overflow(name).into())
}

fn bitwise(name: &'static str, x: Static, y: Static, op: fn(u128, u128) -> u128) -> Result<Value> {
    match (x.unsigned(), y.unsigned()) {
        (Some(p), Some(q)) => Ok(Value::int(Static::new(false, op(p, q)))),
        _ => Err(Fault::Negative(name).into()),
    }
}

fn checked(
    name: &'static str,
    width: u8,
    bits: Option<u64>,
    wrapping: &'static str,
) -> Result<Value> {
    bits.filter(|&bits| bits <= u64::MAX >> (64 - u32::from(width)))
        .map(|bits| word(width, bits))
        .ok_or_else(|| {
            Fault::WordRange {
                op: name,
                wrapping,
                width,
            }
            .into()
        })
}

fn word(width: u8, bits: u64) -> Value {
    Value(Repr::Word(Word::new(width, bits)))
}

fn zero(value: &Value) -> bool {
    match &value.0 {
        Repr::Int(int) => *int == Static::ZERO,
        Repr::Word(word) => word.bits() == 0,
        Repr::Field(field) => field.is_zero(),
        _ => false,
    }
}

fn refused(name: &'static str, expected: &'static str, pair: Pair) -> Error {
    Fault::Argument {
        op: name,
        expected,
        got: pair.kind().tag(),
    }
    .into()
}

fn one() -> Value {
    Value::int(Static::new(false, 1))
}
