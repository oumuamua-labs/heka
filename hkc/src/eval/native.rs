// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use heka_rt::field::Limbs;
use heka_rt::fill;
use heka_std::keccak::F1600;
use heka_std::{NativeChiplet, Protocol};
use hekate_core::errors;
use hekate_core::trace::TraceCompatibleField;
use hekate_math::{HardwareField, PackableField, TowerField};
use hekate_program::chiplet::ChipletDef;
use hekate_program::permutation::Service;
use zeroize::Zeroizing;

use crate::syntax::forest::Sym;

use super::Interpreter;
use super::fault::{Fault, Result, Tag};
use super::term::Scalar;
use super::types;
use super::value::{Repr, Seq, Value, Word, depth_over};

macro_rules! linked {
    ($($native:ty),+ $(,)?) => {
        /// Natives hkc links, the Rust side of `defnative` bindings.
        pub(crate) static LINKED: &[Linked] = &[$(Linked::of::<$native>()),+];

        /// Builds the tables of linked native `at` for `calls` in `rows`.
        ///
        /// # Errors
        /// Index past the natives hkc links, or the native's refusal.
        pub(crate) fn defs<F>(at: u16, rows: usize, calls: usize) -> errors::Result<Vec<ChipletDef<F>>>
        where
            F: TowerField + TraceCompatibleField + PackableField + HardwareField + 'static,
            <F as PackableField>::Packed: Copy + Send + Sync,
        {
            let builds = [$(<$native as NativeChiplet>::defs::<F> as Build<F>),+];

            match builds.get(at as usize) {
                Some(build) => build(rows, calls),
                None => Err(errors::Error::InvariantViolation {
                    message: "native index past the natives hkc links",
                }),
            }
        }
    };
}

linked!(F1600);

type Build<F> = fn(usize, usize) -> errors::Result<Vec<ChipletDef<F>>>;

/// Native chiplet hkc links, the Rust side of one `defnative` binding.
pub(crate) struct Linked {
    pub(crate) path: &'static str,
    pub(crate) protocol: Protocol,
    pub(crate) block: usize,
    pub(crate) args: &'static [u8],
    pub(crate) results: &'static [u8],
    pub(crate) service: fn() -> Service,
    pub(crate) hooks: fill::Native,
}

impl Linked {
    const fn of<N: NativeChiplet>() -> Self {
        match N::PROTOCOL {
            Protocol::Pair => assert!(
                same(N::ARGS, N::RESULTS),
                "pair native with results other than its arguments"
            ),
        }

        Self {
            path: N::PATH,
            protocol: N::PROTOCOL,
            block: N::BLOCK,
            args: N::ARGS,
            results: N::RESULTS,
            service: N::service,
            hooks: fill::Native {
                call: N::call,
                traces: N::traces,
                tables: N::TABLES,
            },
        }
    }
}

/// Function `defnative` binds, the linked native it
/// calls and the types of its parameters and result.
#[derive(Debug)]
pub(crate) struct Native {
    pub(crate) at: u16,
    pub(crate) params: Seq,
    pub(crate) result: Value,
    pub(crate) depth: u16,
}

impl Native {
    pub(crate) fn linked(&self) -> &'static Linked {
        &LINKED[self.at as usize]
    }
}

/// Binds the native at `path` to `params` and `result`,
/// types whose leaves must be words of the native's widths.
pub(crate) fn bind(
    interp: &mut Interpreter,
    path: Sym,
    params: Seq,
    result: Value,
) -> Result<Native> {
    let at = {
        let name = interp.forest.name(path);

        LINKED
            .iter()
            .position(|linked| linked.path == name)
            .ok_or(Fault::UnknownNative(path))?
    };

    let mut words = true;
    let mut args = Vec::with_capacity(LINKED[at].args.len());

    for ty in params.items() {
        words &= widths(interp, ty, &mut args)?;
    }

    let mut results = Vec::with_capacity(LINKED[at].results.len());

    words &= widths(interp, &result, &mut results)?;

    if !words || args != LINKED[at].args || results != LINKED[at].results {
        return Err(Fault::NativeSignature(path).into());
    }

    let depth = depth_over(params.items().iter().chain([&result]))?;

    Ok(Native {
        at: at as u16,
        params,
        result,
        depth,
    })
}

/// Runs `native` on `args` outside the check, as its trace
/// computes it, each argument coerced to its parameter's type.
pub(crate) fn apply(interp: &mut Interpreter, native: &Native, args: &[Value]) -> Result<Value> {
    let linked = native.linked();
    let params = native.params.items();
    let count = params.len() as u32;

    if args.len() != params.len() {
        return Err(Fault::Arity {
            min: count,
            max: Some(count),
            got: args.len() as u32,
        }
        .into());
    }

    let mut leaves = Zeroizing::new(Vec::with_capacity(linked.args.len()));
    for (ty, arg) in params.iter().zip(args) {
        let coerced = types::coerce(interp, ty, arg.clone())?;
        flatten(&coerced, &mut leaves)?;
    }

    let mut results = Zeroizing::new(vec![[0, 0]; linked.results.len()]);

    (linked.hooks.call)(&leaves, &mut results).map_err(|error| Fault::NativeCall {
        at: native.at,
        error,
    })?;

    let mut next = results.iter().copied();

    types::build(interp, &native.result, &mut |_, scalar| {
        let leaf = next
            .next()
            .ok_or_else(|| refused(native, "results past its leaves"))?;
        match scalar {
            Scalar::Word(width) if leaf[1] == 0 && leaf[0] >> width == 0 => {
                Ok(Value(Repr::Word(Word::new(width, leaf[0] as u64))))
            }
            _ => Err(refused(native, "result leaf wider than its type")),
        }
    })
}

fn widths(interp: &mut Interpreter, ty: &Value, out: &mut Vec<u8>) -> Result<bool> {
    let mut words = true;

    types::build(interp, ty, &mut |_, scalar| {
        match scalar {
            Scalar::Word(width) => out.push(width),
            Scalar::Field(_) | Scalar::Int(_) => words = false,
        }

        Ok(Value::NIL)
    })?;

    Ok(words)
}

fn flatten(value: &Value, leaves: &mut Vec<Limbs>) -> Result<()> {
    match &value.0 {
        Repr::Word(word) => leaves.push([u128::from(word.bits()), 0]),
        Repr::Vector(seq) | Repr::List(seq) => {
            for item in seq.items() {
                flatten(item, leaves)?;
            }
        }
        Repr::Record(record) => {
            for field in record.fields() {
                flatten(field, leaves)?;
            }
        }
        _ => return Err(Fault::NoBits(Tag::of(value)).into()),
    }

    Ok(())
}

const fn same(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }

    let mut at = 0;
    while at < left.len() {
        if left[at] != right[at] {
            return false;
        }

        at += 1;
    }

    true
}

fn refused(native: &Native, message: &'static str) -> super::fault::Error {
    Fault::NativeCall {
        at: native.at,
        error: errors::Error::Protocol {
            protocol: native.linked().path,
            message,
        },
    }
    .into()
}
