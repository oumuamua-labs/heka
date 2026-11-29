// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fmt::Write as _;

use crate::eval::Interpreter;
use crate::eval::types::{self, Type};
use crate::eval::value::{Repr, Value};
use crate::rt::field::Tower;

use super::Assembly;

/// Value every leaf of one generated vector takes.
#[derive(Clone, Copy)]
pub enum Fill {
    /// Zero.
    Zeros,

    /// Every bit set.
    Ones,

    /// Bits drawn from this seed.
    Drawn(u64),
}

/// Writes vector `fill` over the non-static parameters
/// of `assembly` as Heka source, one string per parameter
/// in order.
///
/// # Errors
/// Position of the first parameter whose type `hkc test` draws no value of.
pub fn vector(assembly: &Assembly, interp: &Interpreter, fill: Fill) -> Result<Vec<String>, usize> {
    let mut state = match fill {
        Fill::Drawn(seed) => seed,
        Fill::Zeros | Fill::Ones => 0,
    };

    assembly
        .params()
        .iter()
        .enumerate()
        .map(|(at, (ty, _))| {
            let mut text = String::new();
            source(interp, ty, fill, &mut state, &mut text).ok_or(at)?;

            Ok(text)
        })
        .collect()
}

/// Gives the seed of drawn vector `at` of instance `name` under `seed`.
pub fn seed(seed: u64, name: &str, at: u32) -> u64 {
    let hash = name
        .bytes()
        .fold(seed ^ 0xCBF2_9CE4_8422_2325, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01B3)
        });

    let mut state = hash ^ u64::from(at);

    splitmix(&mut state)
}

fn source(
    interp: &Interpreter,
    ty: &Value,
    fill: Fill,
    state: &mut u64,
    w: &mut String,
) -> Option<()> {
    match &ty.0 {
        Repr::Type(Type::Uint(width)) => write!(w, "{}", leaf(u32::from(*width), fill, state)).ok(),
        Repr::Type(Type::Field(Tower::B256)) => {
            let (low, high) = (leaf(128, fill, state), leaf(128, fill, state));

            write!(w, "(as gf256 [(as gf128 {low}) (as gf128 {high})])").ok()
        }
        Repr::Type(Type::Field(tower)) => write!(w, "{}", leaf(tower.bits(), fill, state)).ok(),
        Repr::Type(Type::Struct(data)) => {
            w.push('{');

            for (at, (name, field)) in data.fields.iter().enumerate() {
                if at > 0 {
                    w.push(' ');
                }

                write!(w, ":{} ", interp.forest.name(*name)).ok()?;
                source(interp, field, fill, state, w)?;
            }

            w.push('}');

            Some(())
        }
        _ => {
            let (element, count) = types::array(ty)?;

            w.push('[');

            for at in 0..count {
                if at > 0 {
                    w.push(' ');
                }

                source(interp, element, fill, state, w)?;
            }

            w.push(']');

            Some(())
        }
    }
}

fn leaf(bits: u32, fill: Fill, state: &mut u64) -> u128 {
    let mask = u128::MAX >> (128 - bits);
    match fill {
        Fill::Zeros => 0,
        Fill::Ones => mask,
        Fill::Drawn(_) => {
            ((u128::from(splitmix(state)) << 64) | u128::from(splitmix(state))) & mask
        }
    }
}

fn splitmix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);

    let mut mixed = *state;
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);

    mixed ^ (mixed >> 31)
}
