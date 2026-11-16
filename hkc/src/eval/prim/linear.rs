// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use super::{Backend, Gate, Index, Operand, Site, choose, mask, pick, word_of};
use crate::eval::value::{Field, Tower};

/// Applies `gate` to each pair of operand bits and commits nothing.
/// XOR builds its word face from the operand words alone.
pub(super) fn gate<B: Backend>(site: &mut Site<'_, '_, B>, gate: Gate) {
    let (x, y) = (site.operands[0], site.operands[1]);
    match gate {
        Gate::Xor => {
            if site.need.word {
                let words = (word_of(site.backend, x), word_of(site.backend, y));
                site.out.word = Some(site.backend.add(words.0, words.1));
            }

            if site.need.bits {
                for (&a, &b) in x.bits.iter().zip(y.bits) {
                    let bit = site.backend.add(a, b);
                    site.out.bits.push(bit);
                }
            }
        }
        Gate::And | Gate::Or => {
            let mut bits = Vec::with_capacity(x.bits.len());
            for (&a, &b) in x.bits.iter().zip(y.bits) {
                let product = site.backend.mul(a, b);
                let bit = match gate {
                    Gate::And => product,
                    _ => site.backend.sum(&[a, b, product]),
                };

                bits.push(bit);
            }

            site.give(&bits);
        }
    }
}

/// Complements each bit as `1 + x_k`, and the word face as `x`
/// plus the constant with all `width` coordinates set.
pub(super) fn not<B: Backend>(site: &mut Site<'_, '_, B>, width: u8) {
    let x = site.operands[0];

    if site.need.word {
        let word = word_of(site.backend, x);
        let ones = site.backend.constant(mask(u32::from(width)));

        site.out.word = Some(site.backend.add(word, ones));
    }

    if site.need.bits {
        let one = site.backend.constant(1);
        for &bit in x.bits {
            let flipped = site.backend.add(one, bit);
            site.out.bits.push(flipped);
        }
    }
}

/// Places the bits `index` picks from the operand bits,
/// with constant zeros in places shifts empty.
pub(super) fn index<B: Backend>(site: &mut Site<'_, '_, B>, index: Index) {
    let x = site.operands[0].bits;
    let n = x.len();

    let bits: Vec<B::Expr> = match index {
        Index::Shl(by) => {
            let (by, zero) = (usize::from(by), site.backend.constant(0));

            (0..n)
                .map(|k| match k.checked_sub(by) {
                    Some(from) => x[from],
                    None => zero,
                })
                .collect()
        }
        Index::Shr(by) => {
            let (by, zero) = (usize::from(by), site.backend.constant(0));

            (0..n)
                .map(|k| x.get(k + by).copied().unwrap_or(zero))
                .collect()
        }
        Index::Rotl(by) => (0..n).map(|k| x[(k + n - usize::from(by)) % n]).collect(),
        Index::Rotr(by) => (0..n).map(|k| x[(k + usize::from(by)) % n]).collect(),
        Index::Bit(at) => vec![x[usize::from(at)]],
        Index::Slice { from, to, .. } => site
            .operands
            .iter()
            .flat_map(|faces| faces.bits.iter().copied())
            .skip(usize::from(from))
            .take(usize::from(to - from))
            .collect(),
    };

    site.give(&bits);
}

/// Hands the operand on in wider type as the same element,
/// its bits padded with zeros up to `width`.
pub(super) fn widen<B: Backend>(site: &mut Site<'_, '_, B>, width: u8) {
    let x = site.operands[0];

    if site.need.word {
        site.out.word = Some(word_of(site.backend, x));
    }

    if site.need.bits {
        let zero = site.backend.constant(0);

        site.out.bits.extend_from_slice(x.bits);
        site.out.bits.resize(usize::from(width), zero);
    }
}

/// Writes the faces of `if` on witness bit, each
/// chosen from the arms' faces as `choose` does.
/// Bit arm beside field arm reads zeros above its bit.
pub(super) fn select<B: Backend>(site: &mut Site<'_, '_, B>, width: u8) {
    let (c, x, y) = (site.operands[0], site.operands[1], site.operands[2]);
    let c = word_of(site.backend, c);

    if site.need.word {
        let words = (word_of(site.backend, x), word_of(site.backend, y));
        site.out.word = Some(choose(site.backend, c, words.0, words.1));
    }

    if site.need.bits {
        let zero = site.backend.constant(0);
        for k in 0..usize::from(width) {
            let a = x.bits.get(k).copied().unwrap_or(zero);
            let b = y.bits.get(k).copied().unwrap_or(zero);
            let bit = choose(site.backend, c, a, b);

            site.out.bits.push(bit);
        }
    }
}

/// Adds the operands' words in the field.
pub(super) fn field_add<B: Backend>(site: &mut Site<'_, '_, B>) {
    let words = (
        word_of(site.backend, site.operands[0]),
        word_of(site.backend, site.operands[1]),
    );

    if site.need.word {
        site.out.word = Some(site.backend.add(words.0, words.1));
    }
}

/// Multiplies the operands' words in the field, adding their degrees.
pub(super) fn field_mul<B: Backend>(site: &mut Site<'_, '_, B>) {
    let words = (
        word_of(site.backend, site.operands[0]),
        word_of(site.backend, site.operands[1]),
    );

    if site.need.word {
        site.out.word = Some(site.backend.mul(words.0, words.1));
    }
}

/// Yields the gate on the operand values, bit by bit.
pub(super) fn fill_gate(operands: &[Operand], gate: Gate) -> u128 {
    let (x, y) = (operands[0].value, operands[1].value);
    match gate {
        Gate::And => x & y,
        Gate::Or => x | y,
        Gate::Xor => x ^ y,
    }
}

/// Yields the complement of the operand's `width` bits.
pub(super) fn fill_not(operands: &[Operand], width: u8) -> u128 {
    !operands[0].value & mask(u32::from(width))
}

/// Yields the bits `index` picks, the operands laid end to end for slices.
pub(super) fn fill_index(operands: &[Operand], index: Index) -> u128 {
    let x = operands[0];
    let n = u32::from(x.width);

    match index {
        Index::Shl(by) => (x.value << by) & mask(n),
        Index::Shr(by) => x.value >> by,
        Index::Rotl(by) => rotate(x.value, n, u32::from(by)),
        Index::Rotr(by) => rotate(x.value, n, (n - u32::from(by)) % n),
        Index::Bit(at) => (x.value >> at) & 1,
        Index::Slice { from, to, .. } => window(operands, u32::from(from), u32::from(to)),
    }
}

/// Yields the arm that bit `c` picks, masked without branch.
pub(super) fn fill_select(operands: &[Operand]) -> u128 {
    pick(operands[0].value, operands[1].value, operands[2].value)
}

/// Yields the field product in `tower`, multiplied flat.
pub(super) fn fill_field_mul(operands: &[Operand], tower: Tower) -> u128 {
    let x = Field::from_coordinates(tower, operands[0].value);
    let y = Field::from_coordinates(tower, operands[1].value);

    x.mul(y).coordinates()
}

/// Rotates the low `width` bits of `value` toward the top by `by` places.
fn rotate(value: u128, width: u32, by: u32) -> u128 {
    match by {
        0 => value,
        _ => ((value << by) | (value >> (width - by))) & mask(width),
    }
}

/// Reads bits `from` to `to` of the operands laid end to end, the first lowest.
fn window(operands: &[Operand], from: u32, to: u32) -> u128 {
    let mut value = 0u128;
    let mut start = 0u32;

    for operand in operands {
        let end = start + u32::from(operand.width);
        let (low, high) = (from.max(start), to.min(end));

        if low < high {
            let bits = (operand.value >> (low - start)) & mask(high - low);
            value |= bits << (low - from);
        }

        start = end;
    }

    value
}
