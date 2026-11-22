// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use super::{Backend, Operand, Schoolbook, Site, choose, mask, pick, word_of};

/// Constrains `x + y`, or `x - y` when `borrow`, over the operands' bits.
/// Carries below the top are committed cells, and `checked` also holds
/// the top carry at zero, the overflow that `+` and `-` refuse.
pub(super) fn sum<B: Backend>(site: &mut Site<'_, '_, B>, borrow: bool, checked: bool) {
    let (x, y) = (site.operands[0], site.operands[1]);
    let cells = site.cells;

    define(site, x.bits, y.bits, cells, borrow);

    if checked {
        let overflow = top(site, x.bits, y.bits, cells, borrow);
        site.check(overflow);
    }

    if site.need.bits {
        digits(site, Some(x.bits), y.bits, cells);
    }

    if site.need.word {
        let words = [word_of(site.backend, x), word_of(site.backend, y)];
        site.out.word = Some(packed(site, &words, cells));
    }
}

/// Lowers the wrapping negation `0 - x` over the
/// operand's bits, committing its borrows below the top.
pub(super) fn negate<B: Backend>(site: &mut Site<'_, '_, B>) {
    let x = site.operands[0];
    let cells = site.cells;

    let zero = site.backend.constant(0);
    let zeros = vec![zero; x.bits.len()];

    define(site, &zeros, x.bits, cells, true);

    if site.need.bits {
        digits(site, None, x.bits, cells);
    }

    if site.need.word {
        let words = [word_of(site.backend, x)];
        site.out.word = Some(packed(site, &words, cells));
    }
}

/// Holds the operand at zero and gives zero,
/// the one input checked negation `-` accepts.
pub(super) fn zero<B: Backend>(site: &mut Site<'_, '_, B>, width: u8) {
    let word = word_of(site.backend, site.operands[0]);

    site.check(word);

    let zero = site.backend.constant(0);

    if site.need.word {
        site.out.word = Some(zero);
    }

    if site.need.bits {
        site.out
            .bits
            .extend(std::iter::repeat_n(zero, usize::from(width)));
    }
}

/// Binds the bit of `x < y`, the top borrow of `x - y`, committing the
/// borrows below it. `swap` and `flip` turn it into `>`, `<=` or `>=`.
pub(super) fn below<B: Backend>(site: &mut Site<'_, '_, B>, swap: bool, flip: bool) {
    let (x, y) = match swap {
        false => (site.operands[0], site.operands[1]),
        true => (site.operands[1], site.operands[0]),
    };

    let cells = site.cells;

    define(site, x.bits, y.bits, cells, true);

    let bit = top(site, x.bits, y.bits, cells, true);

    let bit = match flip {
        false => bit,
        true => {
            let one = site.backend.constant(1);
            site.backend.add(one, bit)
        }
    };

    site.give_bit(bit);
}

/// Selects `max` or `min` with the bit of `x < y`,
/// committing its borrows as `below` does.
pub(super) fn extreme<B: Backend>(site: &mut Site<'_, '_, B>, max: bool) {
    let (x, y) = (site.operands[0], site.operands[1]);
    let cells = site.cells;

    define(site, x.bits, y.bits, cells, true);

    let less = top(site, x.bits, y.bits, cells, true);

    let (kept, other) = match max {
        true => (y, x),
        false => (x, y),
    };

    if site.need.word {
        let words = (word_of(site.backend, kept), word_of(site.backend, other));
        site.out.word = Some(choose(site.backend, less, words.0, words.1));
    }

    if site.need.bits {
        for (&kept, &other) in kept.bits.iter().zip(other.bits) {
            let bit = choose(site.backend, less, kept, other);
            site.out.bits.push(bit);
        }
    }
}

/// Multiplies through `schoolbook_mul` and holds the
/// product's high half at zero, the overflow check of `*`.
pub(super) fn schoolbook<B: Backend>(site: &mut Site<'_, '_, B>) {
    let (x, y) = (site.operands[0], site.operands[1]);
    let n = x.bits.len();

    let (pp0, mut rest) = site.cells.split_at(n);

    let mut sums = Vec::with_capacity(n.saturating_sub(2));
    for stage in 1..n.saturating_sub(1) {
        let (sum, tail) = rest.split_at(n + stage + 1);

        sums.push(sum);

        rest = tail;
    }

    let mut carries = Vec::with_capacity(n.saturating_sub(1));
    for stage in 1..n {
        let (carry, tail) = rest.split_at(n + stage + 1);

        carries.push(carry);

        rest = tail;
    }

    let scratch = Schoolbook {
        pp0,
        sums: &sums,
        carries: &carries,
    };

    site.backend.schoolbook_mul(x.bits, y.bits, rest, scratch);

    for &high in &rest[n..] {
        site.check(high);
    }

    site.give(&rest[..n]);
}

/// Builds the low `n` bits of `x · y`, one stage per bit of `y`.
/// Stages commit their sums and carries, which keeps carry
/// roots at degree 3, and build nothing above bit `n`.
pub(super) fn truncated<B: Backend>(site: &mut Site<'_, '_, B>) {
    let (x, y) = (site.operands[0], site.operands[1]);
    let n = x.bits.len();

    let (pp0, mut rest) = site.cells.split_at(n);

    for (&cell, &bit) in pp0.iter().zip(x.bits) {
        let product = site.backend.mul(y.bits[0], bit);
        let held = site.backend.add(cell, product);

        site.hold(held);
    }

    let mut acc = pp0.to_vec();
    for at in 1..n {
        match at + 1 < n {
            true => {
                let (sums, tail) = rest.split_at(n - at);
                let (carries, tail) = tail.split_at(n - at - 1);

                rest = tail;

                stage(site, x.bits, y.bits[at], at, &mut acc, sums, carries);
            }
            false => {
                let term = site.backend.mul(y.bits[at], x.bits[0]);
                acc[at] = site.backend.add(acc[at], term);
            }
        }
    }

    site.give(&acc);
}

/// Writes the carries that `+` and `+%` commit, or the borrows
/// of `-` and `-%` when `borrow`, and yields the `n`-bit result.
pub(super) fn fill_sum(operands: &[Operand], cells: &mut [u128], n: u8, borrow: bool) -> u128 {
    let (x, y) = (operands[0].value, operands[1].value);

    let total = match borrow {
        true => x.wrapping_sub(y),
        false => x + y,
    };

    if n > 1 {
        cells[0] = ((total ^ x ^ y) >> 1) & mask(u32::from(n) - 1);
    }

    total & mask(u32::from(n))
}

/// Writes the borrows that `-%` commits for `0 - x` and yields the `n`-bit negation.
pub(super) fn fill_negate(operands: &[Operand], cells: &mut [u128], n: u8) -> u128 {
    let x = operands[0].value;
    let total = 0u128.wrapping_sub(x);

    if n > 1 {
        cells[0] = ((total ^ x) >> 1) & mask(u32::from(n) - 1);
    }

    total & mask(u32::from(n))
}

/// Writes the borrows that comparison commits for `x - y` and yields
/// the bit of `<`, `>`, `<=` or `>=` that `swap` and `flip` pick.
pub(super) fn fill_below(
    operands: &[Operand],
    cells: &mut [u128],
    n: u8,
    swap: bool,
    flip: bool,
) -> u128 {
    let (x, y) = match swap {
        false => (operands[0].value, operands[1].value),
        true => (operands[1].value, operands[0].value),
    };

    top_borrow(x, y, cells, n) ^ u128::from(flip)
}

/// Writes the borrows of `x < y` and yields the operand that `max` or `min` keeps.
pub(super) fn fill_extreme(operands: &[Operand], cells: &mut [u128], n: u8, max: bool) -> u128 {
    let (x, y) = (operands[0].value, operands[1].value);
    let less = top_borrow(x, y, cells, n);

    match max {
        true => pick(less, y, x),
        false => pick(less, x, y),
    }
}

/// Writes every cell checked `*` commits, in the layout of
/// `schoolbook_mul`, and yields the low `n` bits of the product.
pub(super) fn fill_schoolbook(operands: &[Operand], cells: &mut [u128], n: u8) -> u128 {
    let (x, y) = (operands[0].value, operands[1].value);
    let n = usize::from(n);
    let sums = n.saturating_sub(2);

    let mut acc = x & spread(y, 0);
    cells[0] = acc;

    for at in 1..n {
        let term = (x & spread(y, at)) << at;
        let next = acc + term;

        cells[sums + at] = ((next ^ acc ^ term) >> 1) & mask((n + at + 1) as u32);

        if at <= sums {
            cells[at] = next;
        }

        acc = next;
    }

    cells[sums + n] = acc;

    acc & mask(n as u32)
}

/// Writes the partial products and the stage sums and carries
/// `*%` commits, and yields the low `n` bits of the product.
pub(super) fn fill_truncated(operands: &[Operand], cells: &mut [u128], n: u8) -> u128 {
    let (x, y) = (operands[0].value, operands[1].value);
    let n = usize::from(n);

    let mut acc = x & spread(y, 0);
    cells[0] = acc;

    for at in 1..n.saturating_sub(1) {
        let width = (n - at) as u32;
        let high = acc >> at;
        let term = x & spread(y, at) & mask(width);
        let total = high + term;

        cells[2 * at - 1] = total & mask(width);
        cells[2 * at] = ((total ^ high ^ term) >> 1) & mask(width - 1);

        acc = (acc & mask(at as u32)) | ((total & mask(width)) << at);
    }

    x.wrapping_mul(y) & mask(n as u32)
}

/// Adds `bit · x`, moved up by `at` places, into the running
/// sum `acc`, committing `sums` and the `carries` below bit `n`.
fn stage<B: Backend>(
    site: &mut Site<'_, '_, B>,
    x: &[B::Expr],
    bit: B::Expr,
    at: usize,
    acc: &mut [B::Expr],
    sums: &[B::Expr],
    carries: &[B::Expr],
) {
    let n = acc.len();

    let mut carry = None;
    for (place, (&sum, &operand)) in sums.iter().zip(x).enumerate() {
        let k = at + place;
        let term = site.backend.mul(bit, operand);
        let total = site.backend.add(acc[k], term);

        let total = match carry {
            Some(carry) => site.backend.add(total, carry),
            None => total,
        };

        let held = site.backend.add(sum, total);
        site.hold(held);

        if k + 1 < n {
            let out = site.backend.carry_out(acc[k], term, carry);
            let held = site.backend.add(carries[place], out);

            site.hold(held);

            carry = Some(carries[place]);
        }

        acc[k] = sum;
    }
}

/// Defines each cell of `cells` as the carry of `x + y` at
/// its position, or as the borrow of `x - y` when `borrow`.
fn define<B: Backend>(
    site: &mut Site<'_, '_, B>,
    x: &[B::Expr],
    y: &[B::Expr],
    cells: &[B::Expr],
    borrow: bool,
) {
    let mut carry = None;
    for (k, &cell) in cells.iter().enumerate() {
        let out = step(site.backend, x[k], y[k], carry, borrow);
        let held = site.backend.add(cell, out);

        site.hold(held);

        carry = Some(cell);
    }
}

/// Builds the carry or borrow out of the top position, fed by the last committed one.
fn top<B: Backend>(
    site: &mut Site<'_, '_, B>,
    x: &[B::Expr],
    y: &[B::Expr],
    cells: &[B::Expr],
    borrow: bool,
) -> B::Expr {
    let last = y.len() - 1;

    step(
        site.backend,
        x[last],
        y[last],
        cells.last().copied(),
        borrow,
    )
}

/// Builds one position's carry with `carry_out`, or its borrow
/// with `borrow_out`, the two atoms every chain shares.
fn step<B: Backend>(
    backend: &mut B,
    x: B::Expr,
    y: B::Expr,
    carry: Option<B::Expr>,
    borrow: bool,
) -> B::Expr {
    match borrow {
        true => backend.borrow_out(x, y, carry),
        false => backend.carry_out(x, y, carry),
    }
}

/// Writes the result bits of chain over carries `cells`,
/// each `x_k + y_k + c_{k-1}`, with `x` absent for negation.
fn digits<B: Backend>(
    site: &mut Site<'_, '_, B>,
    x: Option<&[B::Expr]>,
    y: &[B::Expr],
    cells: &[B::Expr],
) {
    for (k, &bit) in y.iter().enumerate() {
        let digit = match x {
            Some(x) => site.backend.add(x[k], bit),
            None => bit,
        };

        let digit = match k {
            0 => digit,
            _ => site.backend.add(digit, cells[k - 1]),
        };

        site.out.bits.push(digit);
    }
}

/// Builds the word face of chain result as `words` plus
/// each carry of `cells` at the place above its own.
fn packed<B: Backend>(site: &mut Site<'_, '_, B>, words: &[B::Expr], cells: &[B::Expr]) -> B::Expr {
    let mut terms = Vec::with_capacity(words.len() + cells.len());
    terms.extend_from_slice(words);

    for (k, &cell) in cells.iter().enumerate() {
        terms.push(site.backend.scale(1 << (k + 1), cell));
    }

    site.backend.sum(&terms)
}

/// Writes the borrows of `x - y` below the top bit into `cells`
/// and yields the top borrow, 1 exactly where `x < y`.
fn top_borrow(x: u128, y: u128, cells: &mut [u128], n: u8) -> u128 {
    let borrows = x.wrapping_sub(y) ^ x ^ y;

    if n > 1 {
        cells[0] = (borrows >> 1) & mask(u32::from(n) - 1);
    }

    (borrows >> n) & 1
}

/// Spreads bit `at` of `y` over the whole value, all ones or zero, without branch.
fn spread(y: u128, at: usize) -> u128 {
    0u128.wrapping_sub((y >> at) & 1)
}
