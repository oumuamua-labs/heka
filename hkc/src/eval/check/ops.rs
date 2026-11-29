// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::eval::Interpreter;
use crate::eval::builtins::argument;
use crate::eval::fault::{Fault, Result, Tag};
use crate::eval::term::{Arg, DIVISIONS, Op, Phase, Scalar, Seed, SeedKind, Term};
use crate::eval::types;
use crate::eval::value::{Kind, Repr, Value, pair};
use crate::source::Span;

use super::{EffectKind, derived, each_leaf, exposed, idle, note, rebuild, same_shape, scalar};

/// Builds the term a pairwise operation computes on operands that meet
/// at `kind`, one of them a term; on a witness operand `quot`, `rem` and
/// `mod` have no constraint form and build a term only a `hint` reads.
pub(crate) fn binary(
    interp: &mut Interpreter,
    name: &'static str,
    kind: Kind,
    a: &Value,
    b: &Value,
    span: Span,
) -> Result<Value> {
    let ty = scalar(interp, kind, [a, b], span)?;

    let witness = [a, b].iter().any(|value| {
        value
            .term()
            .is_some_and(|term| term.phase == Phase::Witness)
    });

    let op = match witness && DIVISIONS.contains(&name) {
        true => Op::Computed(name),
        false => Op::Prim(name),
    };

    derived(interp, op, ty, span, &[a, b])
}

/// Builds the bit term a comparison computes on
/// operands that meet at `kind`, one of them a term.
pub(crate) fn compare(
    interp: &mut Interpreter,
    name: &'static str,
    kind: Kind,
    a: &Value,
    b: &Value,
    span: Span,
) -> Result<Value> {
    scalar(interp, kind, [a, b], span)?;

    derived(interp, Op::Prim(name), Scalar::Word(1), span, &[a, b])
}

/// Returns the terms of the parameter `term` stands in for, built from
/// its type `ty`, or `None` when `term` stands in for none. A table's
/// parameter also records `ty`, which coerces the arguments of every call.
pub(crate) fn input(interp: &mut Interpreter, ty: &Value, term: Term) -> Result<Option<Value>> {
    let check = interp.check.as_deref_mut().ok_or_else(idle)?;
    let data = *check.graph.data(term.id);

    if data.op != Op::Placeholder {
        return Ok(None);
    }

    let seed = data.seed;

    if seed.kind == SeedKind::Argument
        && let Some(open) = check.tabled.iter_mut().rev().find(|t| t.result.is_none())
    {
        open.types.push(ty.clone());
    }

    if matches!(seed.kind, SeedKind::Secret | SeedKind::Public) {
        check.params.push((ty.clone(), seed));
    }

    let inputs = types::build(interp, ty, &mut |interp, scalar| {
        let check = interp.check.as_deref_mut().ok_or_else(idle)?;
        let slot = check.slot(scalar.limbs());
        let term = check.graph.add(
            Op::Input(slot),
            scalar,
            Phase::Witness,
            seed.span,
            seed,
            &[],
        )?;

        Ok(Value(Repr::Term(term)))
    })?;

    Ok(Some(inputs))
}

/// Gives the integer term `term` the type an annotation or a cast
/// names, as the word or field element of that type it stands for.
pub(crate) fn width(interp: &mut Interpreter, term: Term, var: u32, ty: Scalar) -> Result<Value> {
    let check = interp.check.as_deref_mut().ok_or_else(idle)?;

    check.graph.fix(var, ty)?;

    Ok(Value(Repr::Term(Term { ty, ..term })))
}

/// Reads a vector at a fixed index, one element per row:
/// each leaf of the result streams that leaf of every element.
/// A witness index is refused, since secret indexing goes through RAM.
pub(crate) fn stream(
    interp: &mut Interpreter,
    op: &'static str,
    coll: &Value,
    at: &Value,
    span: Span,
) -> Result<Value> {
    let term = match at.term() {
        Some(term) if !matches!(term.ty, Scalar::Field(_)) => term,
        _ => return Err(argument(op, "index from 0", at)),
    };

    if term.phase == Phase::Witness {
        note(interp, term);
        return Err(Fault::WitnessIndex(Tag::of(at)).into());
    }

    let items: &[Value] = match &coll.0 {
        Repr::List(seq) | Repr::Vector(seq) => seq.items(),
        _ => return Err(argument(op, "list or vector", coll)),
    };

    let Some((first, rest)) = items.split_first() else {
        return Err(Fault::Index { index: 0, count: 0 }.into());
    };

    for item in rest {
        if !same_shape(&mut interp.meter, first, item)? {
            return Err(Fault::Ragged.into());
        }
    }

    let mut leaves = 0usize;

    each_leaf(&mut interp.meter, first, &mut |_| {
        leaves += 1;

        Ok(())
    })?;

    interp.allocate(leaves.saturating_mul(items.len()))?;

    let mut flat = Vec::with_capacity(leaves * items.len());
    for item in items {
        each_leaf(&mut interp.meter, item, &mut |leaf| {
            flat.push(leaf);

            Ok(())
        })?;
    }

    let mut operands = Vec::with_capacity(items.len() + 1);
    let mut leaf = 0;

    rebuild(interp, first, &mut |interp, _| {
        let column = flat.iter().copied().skip(leaf).step_by(leaves);
        let ty = column_type(interp, op, column.clone(), span)?;

        operands.clear();
        operands.push(at);
        operands.extend(column);

        leaf += 1;

        derived(interp, Op::Stream, ty, span, &operands)
    })
}

/// Takes a value a circuit publishes: every leaf
/// must be witness, the verifier knowing any other,
/// and each one becomes a sink a constraint reads.
pub(crate) fn publish(interp: &mut Interpreter, value: &Value, span: Span) -> Result<Value> {
    exposed(interp, "publish")?;

    if !value.holds_term() {
        return Err(Fault::Known(Phase::Static).into());
    }

    let Interpreter { check, meter, .. } = interp;
    let check = check.as_deref_mut().ok_or_else(idle)?;
    let start = check.args.len();

    let mut known: Option<(Phase, Option<Term>)> = None;

    each_leaf(meter, value, &mut |leaf| {
        match leaf.term() {
            Some(term) if term.phase == Phase::Witness => {
                if let Some(division) = check.graph.hint_only(term.id) {
                    return Err(Fault::HintOnly(division).into());
                }

                check.sinks.push(term.id);
                check.args.push(Arg::Term(term.id));
            }
            Some(term) => {
                known.get_or_insert((term.phase, Some(term)));
            }
            None => {
                known.get_or_insert((Phase::Static, None));
            }
        }

        Ok(())
    })?;

    match known {
        Some((phase, term)) => {
            if let Some(term) = term {
                note(interp, term);
            }

            Err(Fault::Known(phase).into())
        }
        None => {
            check.effect(EffectKind::Publish, start, span, types::of(value));

            Ok(value.clone())
        }
    }
}

/// Gives each number in `value` a witness term the prover fills
/// from it, which the check refuses at its end if no constraint reads.
pub(crate) fn hint(interp: &mut Interpreter, value: &Value, span: Span) -> Result<Value> {
    rebuild(interp, value, &mut |interp, leaf| {
        let check = interp.check.as_deref_mut().ok_or_else(idle)?;

        let ty = match &leaf.0 {
            Repr::Term(term) => term.ty,
            Repr::Word(word) => Scalar::Word(word.width()),
            Repr::Field(field) => Scalar::Field(field.tower()),
            _ => Scalar::Int(check.graph.width()?),
        };

        let arg = check.graph.arg(leaf)?;

        let seed = Seed {
            kind: SeedKind::Hint,
            name: None,
            span,
        };

        let term = check
            .graph
            .add(Op::Hint, ty, Phase::Witness, span, seed, &[arg])?;

        check.hints.push(term.id);

        Ok(Value(Repr::Term(term)))
    })
}

/// Forces each term in `value` into a column, refusing a static value.
pub(crate) fn commit(interp: &mut Interpreter, value: &Value, span: Span) -> Result<Value> {
    if !value.holds_term() {
        return Err(Fault::StaticCommit.into());
    }

    rebuild(interp, value, &mut |interp, leaf| match leaf.term() {
        Some(term) => derived(interp, Op::Commit, term.ty, span, &[leaf]),
        None => Ok(leaf.clone()),
    })
}

/// Holds the bit `term` at 1 by a constraint at `span`, refusing
/// a computation with no constraint form outside a `hint`.
pub(crate) fn sink(interp: &mut Interpreter, term: Term, span: Span) -> Result<()> {
    let check = interp.check.as_deref_mut().ok_or_else(idle)?;

    if let Some(division) = check.graph.hint_only(term.id) {
        return Err(Fault::HintOnly(division).into());
    }

    let start = check.args.len();

    check.sinks.push(term.id);
    check.args.push(Arg::Term(term.id));
    check.effect(EffectKind::Assert, start, span, None);

    Ok(())
}

fn column_type<'a>(
    interp: &mut Interpreter,
    op: &'static str,
    column: impl Iterator<Item = &'a Value> + Clone,
    span: Span,
) -> Result<Scalar> {
    let mut joined: Option<(&Value, Kind)> = None;
    for value in column.clone() {
        joined = Some(match joined {
            None => (
                value,
                value.kind().ok_or_else(|| argument(op, "numbers", value))?,
            ),
            Some((first, kind)) => match pair(op, first, value)?.kind() {
                met if met == kind => (first, kind),
                met => (value, met),
            },
        });
    }

    let Some((widest, kind)) = joined else {
        return Err(Fault::Index { index: 0, count: 0 }.into());
    };

    for value in column.clone() {
        pair(op, widest, value)?;
    }

    scalar(interp, kind, column, span)
}
