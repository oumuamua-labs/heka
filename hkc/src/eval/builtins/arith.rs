// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use core::cmp::Ordering;
use std::rc::Rc;

use crate::eval::fault::{Fault, Result, Tag};
use crate::eval::types;
use crate::eval::value::{Field, Pair, Repr, Static, Value, Word, key_eq, map_within, pair};
use crate::eval::{Interpreter, Meter};
use crate::source::Span;

use super::{Builtin, argument, index};

pub(super) static BUILTINS: &[Builtin] = &[
    Builtin::pure("+", 0, None, plus),
    Builtin::pure("-", 1, None, minus),
    Builtin::pure("*", 0, None, times),
    Builtin::pure("/", 1, None, divide),
    Builtin::pure("quot", 2, Some(2), quot),
    Builtin::pure("rem", 2, Some(2), rem),
    Builtin::pure("mod", 2, Some(2), modulo),
    Builtin::pure("inc", 1, Some(1), inc),
    Builtin::pure("dec", 1, Some(1), dec),
    Builtin::pure("max", 1, None, max),
    Builtin::pure("min", 1, None, min),
    Builtin::pure("inv", 1, Some(1), inv),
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
pub(super) fn equal(a: &Value, b: &Value, meter: &mut Meter) -> Result<bool> {
    meter.charge(1)?;

    match (&a.0, &b.0) {
        (
            Repr::Int(_) | Repr::Word(_) | Repr::Field(_),
            Repr::Int(_) | Repr::Word(_) | Repr::Field(_),
        ) => Ok(pair("=", a, b)?.equal()),
        (Repr::List(x) | Repr::Vector(x), Repr::List(y) | Repr::Vector(y)) => {
            Ok(x.same(y) || all_equal(x.items(), y.items(), meter)?)
        }
        (Repr::Map(x), Repr::Map(y)) => {
            if x.same(y) {
                return Ok(true);
            }

            if x.entries().len() != y.entries().len() {
                return Ok(false);
            }

            Ok(map_within(x, y, meter, equal)? && map_within(y, x, meter, equal)?)
        }
        (Repr::Record(x), Repr::Record(y)) => Ok(Rc::ptr_eq(x, y)
            || (Rc::ptr_eq(x.ty(), y.ty()) && all_equal(x.fields(), y.fields(), meter)?)),
        _ => key_eq(a, b, meter),
    }
}

fn plus(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    match args {
        [] => Ok(Value::int(Static::ZERO)),
        _ => fold("+", Arith::Add, args),
    }
}

fn minus(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    match args {
        [value] => negate(value),
        _ => fold("-", Arith::Sub, args),
    }
}

fn times(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    match args {
        [] => Ok(one()),
        _ => fold("*", Arith::Mul, args),
    }
}

fn divide(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    match args {
        [value] => invert("/", value),
        _ => fold("/", Arith::Div, args),
    }
}

fn quot(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    arith("quot", Arith::Quot, &args[0], &args[1])
}

fn rem(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    arith("rem", Arith::Rem, &args[0], &args[1])
}

fn modulo(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    arith("mod", Arith::Mod, &args[0], &args[1])
}

fn inc(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    arith("inc", Arith::Add, &args[0], &one())
}

fn dec(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    arith("dec", Arith::Sub, &args[0], &one())
}

fn max(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    fold("max", Arith::Max, args)
}

fn min(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    fold("min", Arith::Min, args)
}

fn inv(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    invert("inv", &args[0])
}

fn equals(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    chain(args, |a, b| equal(a, b, &mut interp.meter)).map(Value::bit)
}

fn differs(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    chain(args, |a, b| equal(a, b, &mut interp.meter)).map(|same| Value::bit(!same))
}

fn below(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    chain(args, |a, b| Ok(order("<", a, b)?.is_lt())).map(Value::bit)
}

fn above(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    chain(args, |a, b| Ok(order(">", a, b)?.is_gt())).map(Value::bit)
}

fn at_most(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    chain(args, |a, b| Ok(order("<=", a, b)?.is_le())).map(Value::bit)
}

fn at_least(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    chain(args, |a, b| Ok(order(">=", a, b)?.is_ge())).map(Value::bit)
}

fn xor(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    fold("xor", Arith::Xor, args)
}

fn and(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    fold("and", Arith::And, args)
}

fn or(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    fold("or", Arith::Or, args)
}

fn not(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    match &args[0].0 {
        Repr::Word(word) => Ok(Value(Repr::Word(Word::new(word.width(), !word.bits())))),
        _ => Ok(Value::bit(!args[0].truthy())),
    }
}

fn bit_xor(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    fold("bit-xor", Arith::Xor, args)
}

fn bit_and(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    fold("bit-and", Arith::And, args)
}

fn bit_or(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    fold("bit-or", Arith::Or, args)
}

fn shl(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    shift("shl", Direction::Left, &args[0], &args[1])
}

fn shr(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    shift("shr", Direction::Right, &args[0], &args[1])
}

fn bit_shift_left(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    shift("bit-shift-left", Direction::Left, &args[0], &args[1])
}

fn bit_shift_right(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    shift("bit-shift-right", Direction::Right, &args[0], &args[1])
}

fn rotl(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    rotation("rotl", Direction::Left, &args[0], &args[1])
}

fn rotr(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    rotation("rotr", Direction::Right, &args[0], &args[1])
}

fn bits(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    types::bits(interp, &args[0])
}

fn slice(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let start = index("slice", &args[1])?;
    let end = index("slice", &args[2])?;

    types::slice(interp, &args[0], start, end)
}

fn uint(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    match &args[0].0 {
        Repr::Int(width) => types::uint(width),
        _ => Err(argument("u", "static integer", &args[0])),
    }
}

fn cast(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    types::cast(interp, &args[0], args[1].clone())
}

fn words(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    types::words(interp, &args[0])
}

fn fold(name: &'static str, op: Arith, args: &[Value]) -> Result<Value> {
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
        acc = arith(name, op, &acc, arg)?;
    }

    Ok(acc)
}

fn number(name: &'static str, value: &Value) -> Result<Value> {
    match &value.0 {
        Repr::Int(_) | Repr::Word(_) | Repr::Field(_) => Ok(value.clone()),
        _ => Err(argument(name, "numbers", value)),
    }
}

fn arith(name: &'static str, op: Arith, a: &Value, b: &Value) -> Result<Value> {
    match pair(name, a, b)? {
        Pair::Ints(x, y) => on_ints(name, op, x, y).map(Value::int),
        Pair::Words(width, x, y) => {
            let bits = on_words(name, op, width, x, y)?;

            Ok(Value(Repr::Word(Word::new(width, bits))))
        }
        Pair::Fields(x, y) => on_fields(name, op, x, y).map(|field| Value(Repr::Field(field))),
    }
}

fn on_ints(name: &'static str, op: Arith, x: Static, y: Static) -> Result<Static> {
    let divides = matches!(op, Arith::Quot | Arith::Rem | Arith::Mod);

    if divides && y == Static::ZERO {
        return Err(Fault::DivideByZero.into());
    }

    let result = match op {
        Arith::Add => x.add(y),
        Arith::Sub => x.sub(y),
        Arith::Mul => x.mul(y),
        Arith::Quot => x.quot(y),
        Arith::Rem => x.rem(y),
        Arith::Mod => x.modulo(y),
        Arith::Max => Some(x.max(y)),
        Arith::Min => Some(x.min(y)),
        Arith::And => Some(bitwise(name, x, y, |p, q| p & q)?),
        Arith::Or => Some(bitwise(name, x, y, |p, q| p | q)?),
        Arith::Xor => Some(bitwise(name, x, y, |p, q| p ^ q)?),
        Arith::Div => {
            return Err(Fault::Argument {
                op: name,
                expected: "field elements",
                got: Tag::Int,
            }
            .into());
        }
    };

    result.ok_or_else(|| Fault::Overflow(name).into())
}

fn bitwise(name: &'static str, x: Static, y: Static, op: fn(u128, u128) -> u128) -> Result<Static> {
    match (x.unsigned(), y.unsigned()) {
        (Some(p), Some(q)) => Ok(Static::new(false, op(p, q))),
        _ => Err(Fault::Negative(name).into()),
    }
}

fn on_words(name: &'static str, op: Arith, width: u8, x: u64, y: u64) -> Result<u64> {
    let bits = match op {
        Arith::Add => x.wrapping_add(y),
        Arith::Sub => x.wrapping_sub(y),
        Arith::Mul => x.wrapping_mul(y),
        Arith::Quot => x.checked_div(y).ok_or(Fault::DivideByZero)?,
        Arith::Rem | Arith::Mod => x.checked_rem(y).ok_or(Fault::DivideByZero)?,
        Arith::Max => x.max(y),
        Arith::Min => x.min(y),
        Arith::And => x & y,
        Arith::Or => x | y,
        Arith::Xor => x ^ y,
        Arith::Div => {
            return Err(Fault::Argument {
                op: name,
                expected: "field elements",
                got: Tag::Word(width),
            }
            .into());
        }
    };

    Ok(bits)
}

fn on_fields(name: &'static str, op: Arith, x: Field, y: Field) -> Result<Field> {
    match op {
        Arith::Add | Arith::Sub | Arith::Xor => Ok(x.add(y)),
        Arith::Mul => Ok(x.mul(y)),
        Arith::Div if y.is_zero() => Err(Fault::DivideByZero.into()),
        Arith::Div => Ok(x.mul(y.invert())),
        Arith::Quot
        | Arith::Rem
        | Arith::Mod
        | Arith::Max
        | Arith::Min
        | Arith::And
        | Arith::Or => Err(Fault::Argument {
            op: name,
            expected: "integers or words",
            got: Tag::Field(x.tower()),
        }
        .into()),
    }
}

fn negate(value: &Value) -> Result<Value> {
    match &value.0 {
        Repr::Int(int) => Ok(Value::int(int.neg())),
        Repr::Word(word) => Ok(Value(Repr::Word(Word::new(
            word.width(),
            word.bits().wrapping_neg(),
        )))),
        Repr::Field(_) => Ok(value.clone()),
        _ => Err(argument("-", "number", value)),
    }
}

fn invert(name: &'static str, value: &Value) -> Result<Value> {
    match &value.0 {
        Repr::Field(field) if field.is_zero() => Err(Fault::DivideByZero.into()),
        Repr::Field(field) => Ok(Value(Repr::Field(field.invert()))),
        _ => Err(argument(name, "field element", value)),
    }
}

fn chain(args: &[Value], mut test: impl FnMut(&Value, &Value) -> Result<bool>) -> Result<bool> {
    for window in args.windows(2) {
        if !test(&window[0], &window[1])? {
            return Ok(false);
        }
    }

    Ok(true)
}

fn order(name: &'static str, a: &Value, b: &Value) -> Result<Ordering> {
    match pair(name, a, b)? {
        Pair::Ints(x, y) => Ok(x.cmp(&y)),
        Pair::Words(_, x, y) => Ok(x.cmp(&y)),
        Pair::Fields(x, _) => Err(Fault::Argument {
            op: name,
            expected: "integers or words",
            got: Tag::Field(x.tower()),
        }
        .into()),
    }
}

fn all_equal(xs: &[Value], ys: &[Value], meter: &mut Meter) -> Result<bool> {
    if xs.len() != ys.len() {
        return Ok(false);
    }

    for (x, y) in xs.iter().zip(ys) {
        if !equal(x, y, meter)? {
            return Ok(false);
        }
    }

    Ok(true)
}

fn shift(name: &'static str, direction: Direction, value: &Value, amount: &Value) -> Result<Value> {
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
        _ => Err(argument(name, "word or static integer", value)),
    }
}

fn rotation(
    name: &'static str,
    direction: Direction,
    value: &Value,
    amount: &Value,
) -> Result<Value> {
    let amount = index(name, amount)?;

    let Repr::Word(word) = &value.0 else {
        return Err(argument(name, "word", value));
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

fn one() -> Value {
    Value::int(Static::new(false, 1))
}
