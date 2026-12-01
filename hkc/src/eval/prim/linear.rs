// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use heka_rt::kernel::{Gate, Index, mask};

use super::{Backend, Site, choose, word_of};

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
pub(super) fn not<B: Backend>(site: &mut Site<'_, '_, B>, width: u16) {
    let x = site.operands[0];

    if site.need.word {
        let word = word_of(site.backend, x);
        let ones = site.backend.constant([mask(u32::from(width)), 0]);

        site.out.word = Some(site.backend.add(word, ones));
    }

    if site.need.bits {
        let one = site.backend.constant([1, 0]);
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
            let (by, zero) = (usize::from(by), site.backend.constant([0, 0]));

            (0..n)
                .map(|k| match k.checked_sub(by) {
                    Some(from) => x[from],
                    None => zero,
                })
                .collect()
        }
        Index::Shr(by) => {
            let (by, zero) = (usize::from(by), site.backend.constant([0, 0]));

            (0..n)
                .map(|k| x.get(k + by).copied().unwrap_or(zero))
                .collect()
        }
        Index::Rotl(by) => (0..n).map(|k| x[(k + n - usize::from(by)) % n]).collect(),
        Index::Rotr(by) => (0..n).map(|k| x[(k + usize::from(by)) % n]).collect(),
        Index::Bit(at) => vec![x[usize::from(at)]],
        Index::Low(below) => {
            let zero = site.backend.constant([0, 0]);

            (0..n)
                .map(|k| match k < usize::from(below) {
                    true => x[k],
                    false => zero,
                })
                .collect()
        }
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
pub(super) fn widen<B: Backend>(site: &mut Site<'_, '_, B>, width: u16) {
    let x = site.operands[0];

    if site.need.word {
        site.out.word = Some(word_of(site.backend, x));
    }

    if site.need.bits {
        let zero = site.backend.constant([0, 0]);

        site.out.bits.extend_from_slice(x.bits);
        site.out.bits.resize(usize::from(width), zero);
    }
}

/// Writes the faces of `if` on witness bit, each
/// chosen from the arms' faces as `choose` does.
/// Bit arm beside field arm reads zeros above its bit.
pub(super) fn select<B: Backend>(site: &mut Site<'_, '_, B>, width: u16) {
    let (c, x, y) = (site.operands[0], site.operands[1], site.operands[2]);
    let c = word_of(site.backend, c);

    if site.need.word {
        let words = (word_of(site.backend, x), word_of(site.backend, y));
        site.out.word = Some(choose(site.backend, c, words.0, words.1));
    }

    if site.need.bits {
        let zero = site.backend.constant([0, 0]);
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

/// Commits the square root `s` of the operand, held by `s·s = x`
/// on every row, one value since squaring is one to one.
pub(super) fn root<B: Backend>(site: &mut Site<'_, '_, B>) {
    let x = word_of(site.backend, site.operands[0]);
    let root = site.cells[0];

    let square = site.backend.mul(root, root);
    let held = site.backend.add(square, x);

    site.hold(held);

    if site.need.word {
        site.out.word = Some(root);
    }
}
