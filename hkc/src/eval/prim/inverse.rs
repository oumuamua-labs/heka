// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use super::{Backend, Site, word_of};

/// Binds the bit of `x = y`, the zero test of `x + y`.
pub(super) fn equal<B: Backend>(site: &mut Site<'_, '_, B>, width: u16) {
    let (x, y) = (site.operands[0], site.operands[1]);

    let words = (word_of(site.backend, x), word_of(site.backend, y));
    let diff = site.backend.add(words.0, words.1);
    let cells = site.cells;

    let bit = zero(site, diff, cells, width);

    site.give_bit(bit);
}

/// Binds the bit `e` of `diff = 0`, `1 + diff` at width 1.
/// Wider, over cells `[t, e]` it holds `diff·t = 1 + e`, `diff·e = 0`
/// and `t·e = 0`, the last pinning `t` to zero where `diff = 0`.
pub(super) fn zero<B: Backend>(
    site: &mut Site<'_, '_, B>,
    diff: B::Expr,
    cells: &[B::Expr],
    width: u16,
) -> B::Expr {
    let one = site.backend.constant([1, 0]);

    let (inverse, bit) = match width {
        1 => return site.backend.add(one, diff),
        _ => (cells[0], cells[1]),
    };

    let product = site.backend.mul(diff, inverse);
    let held = site.backend.sum(&[product, one, bit]);

    site.hold(held);

    let held = site.backend.mul(diff, bit);

    site.hold(held);

    let held = site.backend.mul(inverse, bit);

    site.hold(held);

    bit
}

/// Commits the inverse of the operand, held by `x·y = 1`, which
/// no cell meets for zero `x`, and at zero where its gate is off.
pub(super) fn inverse<B: Backend>(site: &mut Site<'_, '_, B>) {
    let x = word_of(site.backend, site.operands[0]);
    let inverse = site.cells[0];

    let one = site.backend.constant([1, 0]);
    let product = site.backend.mul(x, inverse);
    let held = site.backend.add(product, one);

    site.check(held);
    site.zero_off(inverse);

    if site.need.word {
        site.out.word = Some(inverse);
    }
}

/// Divides `x` by `y` through the committed inverse of `y`, held by `y·inv = 1`,
/// which no cell meets for zero `y`, and at zero where its gate is off.
pub(super) fn divide<B: Backend>(site: &mut Site<'_, '_, B>) {
    let (x, y) = (site.operands[0], site.operands[1]);

    let words = (word_of(site.backend, x), word_of(site.backend, y));
    let inverse = site.cells[0];

    let one = site.backend.constant([1, 0]);
    let product = site.backend.mul(words.1, inverse);
    let held = site.backend.add(product, one);

    site.check(held);
    site.zero_off(inverse);

    if site.need.word {
        site.out.word = Some(site.backend.mul(words.0, inverse));
    }
}
