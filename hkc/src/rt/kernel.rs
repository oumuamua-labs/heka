// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use zeroize::Zeroize;

use super::field::{self, Tower};

/// Witness side of one primitive table entry,
/// its op on operands of `width` bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Kernel {
    /// Op of the entry, the case `fill` dispatches on.
    pub(crate) lowering: Lowering,

    /// Bits each operand holds, the degree for field operands.
    pub(crate) width: u8,
}

impl Kernel {
    /// Tells whether its cells and result hold zero on the rows its
    /// gate leaves off, where `constrain` holds the inverse cell at zero.
    pub fn zeroed(self) -> bool {
        matches!(self.lowering, Lowering::Inverse | Lowering::Divide)
    }

    /// Cell groups this entry commits, in the order `constrain`
    /// reads their cells and `fill` writes their values.
    pub fn cells(self) -> impl Iterator<Item = Cell> {
        (0..self.groups()).map(move |at| self.group(at))
    }

    /// Computes one row's witness, each committed group's value into
    /// `cells` and the result, words as their bits and field elements
    /// flat. It runs on every row, branch-free over operand values
    /// and allocation-free.
    pub fn fill(self, operands: &[Operand], cells: &mut [u128]) -> u128 {
        let n = self.width;

        match self.lowering {
            Lowering::Add { .. } => fill_sum(operands, cells, n, false),
            Lowering::Sub { .. } => fill_sum(operands, cells, n, true),
            Lowering::Negate { checked: true } => 0,
            Lowering::Negate { checked: false } => fill_negate(operands, cells, n),
            Lowering::Mul { checked: true } => fill_schoolbook(operands, cells, n),
            Lowering::Mul { checked: false } => fill_truncated(operands, cells, n),
            Lowering::Below { swap, flip } => fill_below(operands, cells, n, swap, flip),
            Lowering::Extreme { max } => fill_extreme(operands, cells, n, max),
            Lowering::Equal => fill_equal(operands, cells, self.tower(), n),
            Lowering::Inverse => fill_inverse(operands, cells, self.tower()),
            Lowering::Divide => fill_divide(operands, cells, self.tower()),
            Lowering::Gate(gate) => fill_gate(operands, gate),
            Lowering::Not => fill_not(operands, n),
            Lowering::Index(index) => fill_index(operands, index),
            Lowering::Widen { to } => match operands[0].field {
                Some(tower) => field::promote(tower, tower_of(to), operands[0].value),
                None => operands[0].value,
            },
            Lowering::Select => fill_select(operands),
            Lowering::FieldAdd => operands[0].value ^ operands[1].value,
            Lowering::FieldMul => field::mul(self.tower(), operands[0].value, operands[1].value),
        }
    }

    fn tower(self) -> Tower {
        tower_of(self.width)
    }

    fn groups(self) -> usize {
        let n = usize::from(self.width);
        match self.lowering {
            Lowering::Add { .. }
            | Lowering::Sub { .. }
            | Lowering::Negate { checked: false }
            | Lowering::Below { .. }
            | Lowering::Extreme { .. } => usize::from(n > 1),
            Lowering::Mul { checked: true } => n.saturating_sub(2) + n + 1,
            Lowering::Mul { checked: false } => 1 + 2 * n.saturating_sub(2),
            Lowering::Equal => 2 * usize::from(n > 1),
            Lowering::Inverse | Lowering::Divide => 1,
            _ => 0,
        }
    }

    fn group(self, at: usize) -> Cell {
        let n = self.width;
        let sums = usize::from(n).saturating_sub(2);

        match self.lowering {
            Lowering::Mul { checked: true } => match at {
                0 => Cell::Bits(n),
                at if at <= sums => Cell::Bits(n + at as u8 + 1),
                at if at < sums + usize::from(n) => Cell::Bits(n + (at - sums) as u8 + 1),
                _ => Cell::Bits(2 * n),
            },
            Lowering::Mul { checked: false } => match at {
                0 => Cell::Bits(n),
                _ => {
                    let stage = ((at - 1) / 2 + 1) as u8;
                    match (at - 1) % 2 {
                        0 => Cell::Bits(n - stage),
                        _ => Cell::Bits(n - stage - 1),
                    }
                }
            },
            Lowering::Equal => match at {
                0 => Cell::Field(self.tower()),
                _ => Cell::Bits(1),
            },
            Lowering::Inverse | Lowering::Divide => Cell::Field(self.tower()),
            _ => Cell::Bits(n - 1),
        }
    }
}

/// One operand's value for the witness, its bits for a word and its
/// flat bits for an element of `field`. `width` is its bit width.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Zeroize)]
pub struct Operand {
    pub value: u128,
    pub width: u8,
    #[zeroize(skip)]
    pub field: Option<Tower>,
}

/// Group of committed cells, the unit that `fill` writes one value for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cell {
    /// This many bit cells, packed lowest first into the group's value.
    Bits(u8),

    /// One cell holding this tower field's element.
    Field(Tower),
}

/// How one op becomes constraints, the case `constrain` and `fill` dispatch on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Lowering {
    /// `x + y`, its top carry held at zero when `checked`.
    Add { checked: bool },

    /// `x - y`, its top borrow held at zero when `checked`.
    Sub { checked: bool },

    /// `0 - x`. Checked, it accepts `x` only at zero and gives zero.
    Negate { checked: bool },

    /// `x · y`, its high half held at zero when `checked`.
    Mul { checked: bool },

    /// `x < y`, which `swap` and `flip` turn into `>`, `<=` or `>=`.
    Below { swap: bool, flip: bool },

    /// `max` or `min` of the operands, chosen by the bit of `x < y`.
    Extreme { max: bool },

    /// `x = y`, decided by committing the inverse of `x + y`.
    Equal,

    /// Gate applied bit by bit.
    Gate(Gate),

    /// Complement of each bit.
    Not,

    /// Shift, rotation, slice or bit pick, which only move bits.
    Index(Index),

    /// Same element in wider type of `to` bits.
    Widen { to: u8 },

    /// `if` on witness bit, both arms evaluated.
    Select,

    /// Sum of field elements.
    FieldAdd,

    /// Product of field elements.
    FieldMul,

    /// Inverse of nonzero element.
    Inverse,

    /// Quotient by nonzero element.
    Divide,
}

/// Boolean gate, applied to each pair of bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Gate {
    /// `x · y`.
    And,

    /// `x + y + x · y`.
    Or,

    /// `x + y`.
    Xor,
}

/// Where each result bit comes from among the operand bits. Amounts
/// arrive reduced to the width at most, which `fill` relies on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Index {
    /// Bits moved toward the top by this many places, zeros below.
    Shl(u8),

    /// Bits moved toward the bottom by this many places, zeros above.
    Shr(u8),

    /// Bits rotated toward the top by this many places.
    Rotl(u8),

    /// Bits rotated toward the bottom by this many places.
    Rotr(u8),

    /// Bits `from` to `to` of operands laid end to end, the first
    /// lowest, out of `total` bits the operands hold together,
    /// as flat element of `field` when the result is one.
    Slice {
        from: u16,
        to: u16,
        total: u16,
        field: Option<Tower>,
    },

    /// One bit at this place.
    Bit(u8),
}

/// Mask of the low `width` bits. Widths of 128 and more
/// give all ones, where the plain shift would overflow.
pub(crate) fn mask(width: u32) -> u128 {
    match width {
        128.. => u128::MAX,
        _ => (1 << width) - 1,
    }
}

/// Writes the carries that `+` and `+%` commit, or the borrows
/// of `-` and `-%` when `borrow`, and yields the `n`-bit result.
fn fill_sum(operands: &[Operand], cells: &mut [u128], n: u8, borrow: bool) -> u128 {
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
fn fill_negate(operands: &[Operand], cells: &mut [u128], n: u8) -> u128 {
    let x = operands[0].value;
    let total = 0u128.wrapping_sub(x);

    if n > 1 {
        cells[0] = ((total ^ x) >> 1) & mask(u32::from(n) - 1);
    }

    total & mask(u32::from(n))
}

/// Writes the borrows that comparison commits for `x - y` and yields
/// the bit of `<`, `>`, `<=` or `>=` that `swap` and `flip` pick.
fn fill_below(operands: &[Operand], cells: &mut [u128], n: u8, swap: bool, flip: bool) -> u128 {
    let (x, y) = match swap {
        false => (operands[0].value, operands[1].value),
        true => (operands[1].value, operands[0].value),
    };

    top_borrow(x, y, cells, n) ^ u128::from(flip)
}

/// Writes the borrows of `x < y` and yields the operand that `max` or `min` keeps.
fn fill_extreme(operands: &[Operand], cells: &mut [u128], n: u8, max: bool) -> u128 {
    let (x, y) = (operands[0].value, operands[1].value);
    let less = top_borrow(x, y, cells, n);

    match max {
        true => pick(less, y, x),
        false => pick(less, x, y),
    }
}

/// Writes every cell checked `*` commits, in the layout of
/// `schoolbook_mul`, and yields the low `n` bits of the product.
fn fill_schoolbook(operands: &[Operand], cells: &mut [u128], n: u8) -> u128 {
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
fn fill_truncated(operands: &[Operand], cells: &mut [u128], n: u8) -> u128 {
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

/// Writes the inverse of `x + y` and the bit `=` commits,
/// zero inverting to zero, and yields the bit.
fn fill_equal(operands: &[Operand], cells: &mut [u128], tower: Tower, width: u8) -> u128 {
    let diff = operands[0].value ^ operands[1].value;
    let bit = 1 ^ nonzero(diff);

    if width > 1 {
        let element = match operands[0].field.or(operands[1].field) {
            Some(_) => diff,
            None => field::flat(tower, diff),
        };

        cells[0] = field::invert(tower, element);
        cells[1] = bit;
    }

    bit
}

/// Writes the inverse `inv` commits and yields it.
fn fill_inverse(operands: &[Operand], cells: &mut [u128], tower: Tower) -> u128 {
    let inverse = field::invert(tower, operands[0].value);

    cells[0] = inverse;

    inverse
}

/// Writes the inverse of `y` that `/` commits and yields `x` times it.
fn fill_divide(operands: &[Operand], cells: &mut [u128], tower: Tower) -> u128 {
    let inverse = field::invert(tower, operands[1].value);

    cells[0] = inverse;

    field::mul(tower, operands[0].value, inverse)
}

/// Yields the gate on the operand values, bit by bit.
fn fill_gate(operands: &[Operand], gate: Gate) -> u128 {
    let (x, y) = (operands[0].value, operands[1].value);
    match gate {
        Gate::And => x & y,
        Gate::Or => x | y,
        Gate::Xor => x ^ y,
    }
}

/// Yields the complement of the operand's `width` bits.
fn fill_not(operands: &[Operand], width: u8) -> u128 {
    !operands[0].value & mask(u32::from(width))
}

/// Yields the bits `index` picks, the operands laid end to end for slices.
fn fill_index(operands: &[Operand], index: Index) -> u128 {
    let x = operands[0];
    let n = u32::from(x.width);

    match index {
        Index::Shl(by) => (x.value << by) & mask(n),
        Index::Shr(by) => x.value >> by,
        Index::Rotl(by) => rotate(x.value, n, u32::from(by)),
        Index::Rotr(by) => rotate(x.value, n, (n - u32::from(by)) % n),
        Index::Bit(at) => match x.field {
            Some(tower) => field::tower_bit(tower, x.value, u32::from(at)),
            None => (x.value >> at) & 1,
        },
        Index::Slice {
            from,
            to,
            field: into,
            ..
        } => {
            let bits = window(operands, u32::from(from), u32::from(to));
            match into {
                Some(tower) => field::flat(tower, bits),
                None => bits,
            }
        }
    }
}

/// Yields the arm that bit `c` picks, masked without branch.
fn fill_select(operands: &[Operand]) -> u128 {
    pick(operands[0].value, operands[1].value, operands[2].value)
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
            let coordinates = match operand.field {
                Some(tower) => field::coordinates(tower, operand.value),
                None => operand.value,
            };

            let bits = (coordinates >> (low - start)) & mask(high - low);
            value |= bits << (low - from);
        }

        start = end;
    }

    value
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

/// 1 for nonzero `x` and 0 for zero, by arithmetic alone.
/// Equality fills feed it secret differences.
fn nonzero(x: u128) -> u128 {
    (x | x.wrapping_neg()) >> 127
}

/// `x` when bit `c` is 1 and `y` when it is 0, chosen by mask over secret bit `c`.
fn pick(c: u128, x: u128, y: u128) -> u128 {
    let all = 0u128.wrapping_sub(c & 1);

    y ^ ((x ^ y) & all)
}

/// Smallest tower field holding `width` bits. Inverses that `=` commits
/// for words live there, in the narrowest cell the word allows.
fn tower_of(width: u8) -> Tower {
    match width {
        0..=8 => Tower::B8,
        9..=16 => Tower::B16,
        17..=32 => Tower::B32,
        33..=64 => Tower::B64,
        _ => Tower::B128,
    }
}
