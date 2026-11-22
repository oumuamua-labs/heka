// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use super::{Backend, Operand, Site, nonzero, word_of};
use crate::eval::value::{Field, Tower};

/// Binds the bit of `x = y`. Wider than one bit, it commits the inverse `t`
/// of `x + y` and the bit `e`, held by `(x + y)·t = 1 + e`, `(x + y)·e = 0`
/// and `t·e = 0`, the last pinning `t` to zero where `x = y`.
pub(super) fn equal<B: Backend>(site: &mut Site<'_, '_, B>, width: u8) {
    let (x, y) = (site.operands[0], site.operands[1]);

    let words = (word_of(site.backend, x), word_of(site.backend, y));
    let diff = site.backend.add(words.0, words.1);
    let one = site.backend.constant(1);

    let bit = match width {
        1 => site.backend.add(one, diff),
        _ => {
            let (inverse, bit) = (site.cells[0], site.cells[1]);

            let product = site.backend.mul(diff, inverse);
            let held = site.backend.sum(&[product, one, bit]);

            site.hold(held);

            let held = site.backend.mul(diff, bit);

            site.hold(held);

            let held = site.backend.mul(inverse, bit);

            site.hold(held);

            bit
        }
    };

    site.give_bit(bit);
}

/// Commits the inverse of the operand, held by `x·y = 1`, which
/// no cell meets for zero `x`, and at zero where its gate is off.
pub(super) fn inverse<B: Backend>(site: &mut Site<'_, '_, B>) {
    let x = word_of(site.backend, site.operands[0]);
    let inverse = site.cells[0];

    let one = site.backend.constant(1);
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

    let one = site.backend.constant(1);
    let product = site.backend.mul(words.1, inverse);
    let held = site.backend.add(product, one);

    site.check(held);
    site.zero_off(inverse);

    if site.need.word {
        site.out.word = Some(site.backend.mul(words.0, inverse));
    }
}

/// Writes the inverse of `x + y` and the bit `=` commits,
/// zero inverting to zero, and yields the bit.
pub(super) fn fill_equal(
    operands: &[Operand],
    cells: &mut [u128],
    tower: Tower,
    width: u8,
) -> u128 {
    let diff = operands[0].value ^ operands[1].value;
    let bit = 1 ^ nonzero(diff);

    if width > 1 {
        cells[0] = Field::from_coordinates(tower, diff).invert().coordinates();
        cells[1] = bit;
    }

    bit
}

/// Writes the inverse `inv` commits and yields it.
pub(super) fn fill_inverse(operands: &[Operand], cells: &mut [u128], tower: Tower) -> u128 {
    let inverse = Field::from_coordinates(tower, operands[0].value)
        .invert()
        .coordinates();

    cells[0] = inverse;

    inverse
}

/// Writes the inverse of `y` that `/` commits and yields `x` times it.
pub(super) fn fill_divide(operands: &[Operand], cells: &mut [u128], tower: Tower) -> u128 {
    let inverse = Field::from_coordinates(tower, operands[1].value).invert();

    cells[0] = inverse.coordinates();

    Field::from_coordinates(tower, operands[0].value)
        .mul(inverse)
        .coordinates()
}
