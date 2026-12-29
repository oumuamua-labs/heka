// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use zeroize::Zeroize;

use super::codec::{choice, record};
use super::divide;
use super::field::{self, Limbs, Tower};

/// Witness side of one primitive table entry,
/// its op on operands of `width` bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Kernel {
    /// Op of the entry, the case `fill` dispatches on.
    pub lowering: Lowering,

    /// Bits each operand holds, the degree for field operands.
    pub width: u16,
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

    /// Computes one row's witness into `cells` and the result,
    /// flat for fields, on every row, branch-free over operand
    /// values and allocation-free; none where widening narrows.
    pub fn fill(self, operands: &[Operand], cells: &mut [Limbs]) -> Option<Limbs> {
        let n = self.width;
        let value = match self.lowering {
            Lowering::Add { .. } => fill_sum(operands, cells, n, false),
            Lowering::Sub { .. } => fill_sum(operands, cells, n, true),
            Lowering::Negate { checked: true } => [0, 0],
            Lowering::Negate { checked: false } => fill_negate(operands, cells, n),
            Lowering::Mul { checked: true } => fill_schoolbook(operands, cells, n),
            Lowering::Mul { checked: false } => fill_truncated(operands, cells, n),
            Lowering::Below { swap, flip } => fill_below(operands, cells, n, swap, flip),
            Lowering::Extreme { max } => fill_extreme(operands, cells, n, max),
            Lowering::Equal => fill_equal(operands, cells, self.tower(), n),
            Lowering::Inverse => fill_inverse(operands, cells, self.tower()),
            Lowering::Divide => fill_divide(operands, cells, self.tower()),
            Lowering::Quotient { remainder } => fill_quotient(operands, cells, n, remainder),
            Lowering::QuotientBy { remainder, divisor } => {
                fill_scaled(operands, cells, n, remainder, divisor)
            }
            Lowering::Root => fill_root(operands, cells, self.tower()),
            Lowering::Gate(gate) => fill_gate(operands, gate),
            Lowering::Not => fill_not(operands, n),
            Lowering::Index(index) => fill_index(operands, index),
            Lowering::Widen { into, .. } => match (operands[0].field, into) {
                (Some(from), Some(into)) => field::promote(from, into, operands[0].value)?,
                _ => operands[0].value,
            },
            Lowering::Select => fill_select(operands),
            Lowering::FieldAdd => {
                let (x, y) = (operands[0].value, operands[1].value);

                [x[0] ^ y[0], x[1] ^ y[1]]
            }
            Lowering::FieldMul => field::mul(self.tower(), operands[0].value, operands[1].value),
        };

        Some(value)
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
            Lowering::Inverse | Lowering::Divide | Lowering::Root => 1,
            Lowering::Quotient { .. } => {
                2 + Kernel::product(self.width).groups() + 4 * usize::from(n > 1)
            }
            Lowering::QuotientBy { divisor: 0, .. } => 0,
            Lowering::QuotientBy { divisor, .. } => {
                2 + (divisor.count_ones() as usize + 1) * usize::from(n > 1)
            }
            _ => 0,
        }
    }

    fn product(width: u16) -> Kernel {
        Kernel {
            lowering: Lowering::Mul { checked: true },
            width,
        }
    }

    fn group(self, at: usize) -> Cell {
        let n = self.width;
        let sums = usize::from(n).saturating_sub(2);

        match self.lowering {
            Lowering::Mul { checked: true } => match at {
                0 => Cell::Bits(n),
                at if at <= sums => Cell::Bits(n + at as u16 + 1),
                at if at < sums + usize::from(n) => Cell::Bits(n + (at - sums) as u16 + 1),
                _ => Cell::Bits(2 * n),
            },
            Lowering::Mul { checked: false } => match at {
                0 => Cell::Bits(n),
                _ => {
                    let stage = ((at - 1) / 2 + 1) as u16;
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
            Lowering::Inverse | Lowering::Divide | Lowering::Root => Cell::Field(self.tower()),
            Lowering::Quotient { .. } => {
                let product = Kernel::product(n).groups();
                match at {
                    0 | 1 => Cell::Bits(n),
                    at if at < 2 + product => Kernel::product(n).group(at - 2),
                    at if at < 4 + product => Cell::Bits(n - 1),
                    at if at == 4 + product => Cell::Field(self.tower()),
                    _ => Cell::Bits(1),
                }
            }
            Lowering::QuotientBy { .. } => match at {
                0 | 1 => Cell::Bits(n),
                _ => Cell::Bits(n - 1),
            },
            _ => Cell::Bits(n - 1),
        }
    }
}

record!(Kernel { lowering, width });

/// One operand's value for the witness, its bits for a word and its
/// flat bits for an element of `field`. `width` is its bit width.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Zeroize)]
pub struct Operand {
    pub value: Limbs,
    pub width: u16,
    #[zeroize(skip)]
    pub field: Option<Tower>,
}

/// Group of committed cells, the unit that `fill` writes one value for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cell {
    /// This many bit cells, packed lowest first into the group's value.
    Bits(u16),

    /// One element of this tower field, two B128 cells for `gf256`.
    Field(Tower),
}

/// How one op becomes constraints, the case `constrain` and `fill` dispatch on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lowering {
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

    /// Same element in wider type of `to` bits, in field `into` if one.
    Widen { to: u16, into: Option<Tower> },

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

    /// Quotient of words, or remainder when `remainder`, zero
    /// divisor giving all ones and dividend as `divide::words` does.
    Quotient { remainder: bool },

    /// `Quotient` by constant `divisor` below `2^width`, its product
    /// the sum of shifted quotients, zero giving all ones and dividend.
    QuotientBy { remainder: bool, divisor: u64 },

    /// Square root of field element, one value since squaring is one to one.
    Root,
}

choice!(Lowering {
    0 => Add { checked },
    1 => Sub { checked },
    2 => Negate { checked },
    3 => Mul { checked },
    4 => Below { swap, flip },
    5 => Extreme { max },
    6 => Equal,
    7 => Gate(gate),
    8 => Not,
    9 => Index(index),
    10 => Widen { to, into },
    11 => Select,
    12 => FieldAdd,
    13 => FieldMul,
    14 => Inverse,
    15 => Divide,
    16 => Quotient { remainder },
    17 => QuotientBy { remainder, divisor },
    18 => Root,
});

/// Boolean gate, applied to each pair of bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    /// `x · y`.
    And,

    /// `x + y + x · y`.
    Or,

    /// `x + y`.
    Xor,
}

choice!(Gate { 0 => And, 1 => Or, 2 => Xor });

/// Where each result bit comes from among the operand bits. Amounts
/// arrive reduced to the width at most, which `fill` relies on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Index {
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

    /// Bits below this place, zeros above.
    Low(u8),
}

choice!(Index {
    0 => Shl(by),
    1 => Shr(by),
    2 => Rotl(by),
    3 => Rotr(by),
    4 => Slice { from, to, total, field },
    5 => Bit(at),
    6 => Low(below),
});

/// Mask of the low `width` bits. Widths of 128 and more
/// give all ones, where the plain shift would overflow.
pub fn mask(width: u32) -> u128 {
    match width {
        128.. => u128::MAX,
        _ => (1 << width) - 1,
    }
}

/// Writes the carries that `+` and `+%` commit, or the borrows
/// of `-` and `-%` when `borrow`, and yields the `n`-bit result.
fn fill_sum(operands: &[Operand], cells: &mut [Limbs], n: u16, borrow: bool) -> Limbs {
    let (x, y) = (operands[0].value[0], operands[1].value[0]);

    let total = match borrow {
        true => x.wrapping_sub(y),
        false => x + y,
    };

    if n > 1 {
        cells[0] = [((total ^ x ^ y) >> 1) & mask(u32::from(n) - 1), 0];
    }

    [total & mask(u32::from(n)), 0]
}

/// Writes the borrows that `-%` commits for `0 - x` and yields the `n`-bit negation.
fn fill_negate(operands: &[Operand], cells: &mut [Limbs], n: u16) -> Limbs {
    let x = operands[0].value[0];
    let total = 0u128.wrapping_sub(x);

    if n > 1 {
        cells[0] = [((total ^ x) >> 1) & mask(u32::from(n) - 1), 0];
    }

    [total & mask(u32::from(n)), 0]
}

/// Writes the borrows that comparison commits for `x - y` and yields
/// the bit of `<`, `>`, `<=` or `>=` that `swap` and `flip` pick.
fn fill_below(operands: &[Operand], cells: &mut [Limbs], n: u16, swap: bool, flip: bool) -> Limbs {
    let (x, y) = match swap {
        false => (operands[0].value[0], operands[1].value[0]),
        true => (operands[1].value[0], operands[0].value[0]),
    };

    [top_borrow(x, y, cells, n) ^ u128::from(flip), 0]
}

/// Writes the borrows of `x < y` and yields the operand that `max` or `min` keeps.
fn fill_extreme(operands: &[Operand], cells: &mut [Limbs], n: u16, max: bool) -> Limbs {
    let (x, y) = (operands[0].value[0], operands[1].value[0]);
    let less = top_borrow(x, y, cells, n);

    match max {
        true => [pick(less, y, x), 0],
        false => [pick(less, x, y), 0],
    }
}

/// Writes every cell checked `*` commits, in the layout of
/// `schoolbook_mul`, and yields the low `n` bits of the product.
fn fill_schoolbook(operands: &[Operand], cells: &mut [Limbs], n: u16) -> Limbs {
    let (x, y) = (operands[0].value[0], operands[1].value[0]);
    let n = usize::from(n);
    let sums = n.saturating_sub(2);

    let mut acc = x & spread(y, 0);
    cells[0] = [acc, 0];

    for at in 1..n {
        let term = (x & spread(y, at)) << at;
        let next = acc + term;

        cells[sums + at] = [((next ^ acc ^ term) >> 1) & mask((n + at + 1) as u32), 0];

        if at <= sums {
            cells[at] = [next, 0];
        }

        acc = next;
    }

    cells[sums + n] = [acc, 0];

    [acc & mask(n as u32), 0]
}

/// Writes the partial products and the stage sums and carries
/// `*%` commits, and yields the low `n` bits of the product.
fn fill_truncated(operands: &[Operand], cells: &mut [Limbs], n: u16) -> Limbs {
    let (x, y) = (operands[0].value[0], operands[1].value[0]);
    let n = usize::from(n);

    let mut acc = x & spread(y, 0);
    cells[0] = [acc, 0];

    for at in 1..n.saturating_sub(1) {
        let width = (n - at) as u32;
        let high = acc >> at;
        let term = x & spread(y, at) & mask(width);
        let total = high + term;

        cells[2 * at - 1] = [total & mask(width), 0];
        cells[2 * at] = [((total ^ high ^ term) >> 1) & mask(width - 1), 0];

        acc = (acc & mask(at as u32)) | ((total & mask(width)) << at);
    }

    [x.wrapping_mul(y) & mask(n as u32), 0]
}

/// Writes the inverse of `x + y` and the bit `=` commits,
/// zero inverting to zero, and yields the bit.
fn fill_equal(operands: &[Operand], cells: &mut [Limbs], tower: Tower, width: u16) -> Limbs {
    let (x, y) = (operands[0].value, operands[1].value);
    let diff = [x[0] ^ y[0], x[1] ^ y[1]];
    let bit = 1 ^ nonzero(diff[0] | diff[1]);

    if width > 1 {
        let element = match operands[0].field.or(operands[1].field) {
            Some(_) => diff,
            None => field::flat(tower, diff),
        };

        cells[0] = field::invert(tower, element);
        cells[1] = [bit, 0];
    }

    [bit, 0]
}

/// Writes the inverse `inv` commits and yields it.
fn fill_inverse(operands: &[Operand], cells: &mut [Limbs], tower: Tower) -> Limbs {
    let inverse = field::invert(tower, operands[0].value);

    cells[0] = inverse;

    inverse
}

/// Writes the inverse of `y` that `/` commits and yields `x` times it.
fn fill_divide(operands: &[Operand], cells: &mut [Limbs], tower: Tower) -> Limbs {
    let inverse = field::invert(tower, operands[1].value);

    cells[0] = inverse;

    field::mul(tower, operands[0].value, inverse)
}

/// Writes the quotient, remainder and cells `Quotient` commits,
/// and yields the remainder when `remainder`, else the quotient.
fn fill_quotient(operands: &[Operand], cells: &mut [Limbs], n: u16, remainder: bool) -> Limbs {
    let (x, y) = (operands[0].value[0], operands[1].value[0]);
    let (q, r) = divide::words(n, x as u64, y as u64);
    let (q, r) = (u128::from(q), u128::from(r));

    cells[0] = [q, 0];
    cells[1] = [r, 0];

    let product = Kernel::product(n).groups();
    let wide = usize::from(n > 1);

    let (products, rest) = cells[2..].split_at_mut(product);
    let (carries, rest) = rest.split_at_mut(wide);
    let (borrows, zero) = rest.split_at_mut(wide);

    let low = fill_schoolbook(&[word(q, n), word(y, n)], products, n);

    fill_sum(&[word(low[0], n), word(r, n)], carries, n, false);
    top_borrow(r, y, borrows, n);
    fill_equal(&[word(y, n), word(0, n)], zero, tower_of(n), n);

    match remainder {
        true => [r, 0],
        false => [q, 0],
    }
}

/// Writes the quotient, remainder and cells `QuotientBy` commits for `divisor`,
/// and yields the remainder when `remainder`, else the quotient.
fn fill_scaled(
    operands: &[Operand],
    cells: &mut [Limbs],
    n: u16,
    remainder: bool,
    divisor: u64,
) -> Limbs {
    let x = operands[0].value[0];

    let (q, r) = divide::words(n, x as u64, divisor);
    let (q, r) = (u128::from(q), u128::from(r));

    if divisor != 0 {
        cells[0] = [q, 0];
        cells[1] = [r, 0];
    }

    if divisor != 0 && n > 1 {
        let mut at = 2;
        let mut product = None;

        for place in (0..=divisor.ilog2()).filter(|place| divisor >> place & 1 == 1) {
            let term = q << place;
            product = match product {
                None => Some(term),
                Some(sum) => {
                    let sum = fill_sum(&[word(sum, n), word(term, n)], &mut cells[at..], n, false);
                    at += 1;

                    Some(sum[0])
                }
            };
        }

        let product = product.unwrap_or(0);
        fill_sum(&[word(product, n), word(r, n)], &mut cells[at..], n, false);

        top_borrow(r, u128::from(divisor), &mut cells[at + 1..], n);
    }

    match remainder {
        true => [r, 0],
        false => [q, 0],
    }
}

/// Writes the square root of the operand and yields it.
fn fill_root(operands: &[Operand], cells: &mut [Limbs], tower: Tower) -> Limbs {
    let root = field::root(tower, operands[0].value);
    cells[0] = root;

    root
}

/// Yields the gate on the operand values, bit by bit.
fn fill_gate(operands: &[Operand], gate: Gate) -> Limbs {
    let (x, y) = (operands[0].value[0], operands[1].value[0]);
    match gate {
        Gate::And => [x & y, 0],
        Gate::Or => [x | y, 0],
        Gate::Xor => [x ^ y, 0],
    }
}

/// Yields the complement of the operand's `width` bits.
fn fill_not(operands: &[Operand], width: u16) -> Limbs {
    [!operands[0].value[0] & mask(u32::from(width)), 0]
}

/// Yields the bits `index` picks, the operands laid end to end for slices.
fn fill_index(operands: &[Operand], index: Index) -> Limbs {
    let x = operands[0];
    let (value, n) = (x.value[0], u32::from(x.width));

    match index {
        Index::Shl(by) => [(value << by) & mask(n), 0],
        Index::Shr(by) => [value >> by, 0],
        Index::Rotl(by) => [rotate(value, n, u32::from(by)), 0],
        Index::Rotr(by) => [rotate(value, n, (n - u32::from(by)) % n), 0],
        Index::Bit(at) => match x.field {
            Some(tower) => [field::tower_bit(tower, x.value, u32::from(at)), 0],
            None => [(value >> at) & 1, 0],
        },
        Index::Low(below) => [value & mask(u32::from(below)), 0],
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
fn fill_select(operands: &[Operand]) -> Limbs {
    let (c, x, y) = (operands[0].value[0], operands[1].value, operands[2].value);

    [pick(c, x[0], y[0]), pick(c, x[1], y[1])]
}

/// Rotates the low `width` bits of `value` toward the top by `by` places.
fn rotate(value: u128, width: u32, by: u32) -> u128 {
    match by {
        0 => value,
        _ => ((value << by) | (value >> (width - by))) & mask(width),
    }
}

/// Reads bits `from` to `to` of the operands laid end to end, the first lowest.
fn window(operands: &[Operand], from: u32, to: u32) -> Limbs {
    let mut value = [0u128; 2];
    let mut start = 0u32;

    for operand in operands {
        let end = start + u32::from(operand.width);
        let (low, high) = (from.max(start), to.min(end));

        if low < high {
            let coordinates = match operand.field {
                Some(tower) => field::coordinates(tower, operand.value),
                None => operand.value,
            };

            let mut at = low;
            while at < high {
                let width = (high - at).min(128);
                let bits = field::bits(coordinates, at - start, width);

                field::place(&mut value, bits, at - from, width);

                at += width;
            }
        }

        start = end;
    }

    value
}

/// Writes the borrows of `x - y` below the top bit into `cells`
/// and yields the top borrow, 1 exactly where `x < y`.
fn top_borrow(x: u128, y: u128, cells: &mut [Limbs], n: u16) -> u128 {
    let borrows = x.wrapping_sub(y) ^ x ^ y;

    if n > 1 {
        cells[0] = [(borrows >> 1) & mask(u32::from(n) - 1), 0];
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
fn tower_of(width: u16) -> Tower {
    match width {
        0..=8 => Tower::B8,
        9..=16 => Tower::B16,
        17..=32 => Tower::B32,
        33..=64 => Tower::B64,
        65..=128 => Tower::B128,
        _ => Tower::B256,
    }
}

/// Builds the operand of word `value` at `width` bits.
fn word(value: u128, width: u16) -> Operand {
    Operand {
        value: [value, 0],
        width,
        field: None,
    }
}
