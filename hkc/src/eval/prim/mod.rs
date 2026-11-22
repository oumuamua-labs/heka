// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod chain;
mod inverse;
mod linear;

pub mod divide;

use hekate_gadgets::atoms::int_arith::{self, SchoolbookMulWitness};
use hekate_math::TowerField;
use hekate_program::constraint::builder::{ConstraintSystem, Expr};
use zeroize::Zeroize;

use super::term::{Op, Scalar};
use super::value::Tower;

/// Destination of the constraints the primitive table writes.
/// The in-process build hands each call to hekate's constraint
/// system, and the Rust emitter prints the same calls as source.
pub trait Backend {
    /// Handle to one expression the backend holds, copied freely.
    type Expr: Copy;

    /// Constant field element given by its tower coordinates.
    /// For words, the coordinates are the word's bits.
    fn constant(&mut self, coordinates: u128) -> Self::Expr;

    /// Field sum `x + y`. In characteristic 2 it XORs
    /// coordinates and serves as subtraction too.
    fn add(&mut self, x: Self::Expr, y: Self::Expr) -> Self::Expr;

    /// Field product `x · y`, whose degree is the sum of their degrees.
    fn mul(&mut self, x: Self::Expr, y: Self::Expr) -> Self::Expr;

    /// Product of `x` and the constant of tower coordinates `coordinates`.
    /// Word packing scales bit k by the constant whose coordinate k is set.
    fn scale(&mut self, coordinates: u128, x: Self::Expr) -> Self::Expr;

    /// Sum of all `terms` in one node, the cheap form for
    /// long linear combinations such as word packings.
    fn sum(&mut self, terms: &[Self::Expr]) -> Self::Expr;

    /// Carry out of one position of `x + y`, with `carry`
    /// coming in, as `int_arith::carry_out` builds it. Exact
    /// for boolean carries, the only kind chains feed it.
    fn carry_out(&mut self, x: Self::Expr, y: Self::Expr, carry: Option<Self::Expr>) -> Self::Expr;

    /// Borrow out of one position of `x - y`, with `borrow`
    /// coming in, as `int_arith::borrow_out` builds it. Exact
    /// for boolean borrows, the only kind chains feed it.
    fn borrow_out(
        &mut self,
        x: Self::Expr,
        y: Self::Expr,
        borrow: Option<Self::Expr>,
    ) -> Self::Expr;

    /// Constrains `product` to the full product `x · y` over the
    /// stage cells in `scratch`, as `int_arith::schoolbook_mul`
    /// does. `y` is the multiplier, one stage per bit.
    fn schoolbook_mul(
        &mut self,
        x: &[Self::Expr],
        y: &[Self::Expr],
        product: &[Self::Expr],
        scratch: Schoolbook<'_, Self::Expr>,
    );

    /// Adds constraint `x = 0`. When it fails, preflight names it
    /// by `label`, which leads the report back to the `.hk` source.
    fn constrain(&mut self, label: &'static str, x: Self::Expr);
}

/// Backend that assembly writes whole tables into, reading
/// each trace column on the row a constraint holds on and
/// on the row after it, the last row's next being row 0.
pub trait Trace: Backend {
    /// Reads virtual column `column` on the constraint's row.
    fn col(&mut self, column: usize) -> Self::Expr;

    /// Reads virtual column `column` on the row after it.
    fn next(&mut self, column: usize) -> Self::Expr;

    /// Counts the constraints written into the backend until now.
    fn roots(&self) -> usize;
}

/// Stage cells `schoolbook_mul` commits on its way to the
/// product, in the layout of `int_arith::SchoolbookMulWitness`.
#[derive(Clone, Copy)]
pub struct Schoolbook<'s, E> {
    pub pp0: &'s [E],
    pub sums: &'s [&'s [E]],
    pub carries: &'s [&'s [E]],
}

/// Backend that writes straight into hekate's constraint
/// system, whose AST preflight and the prover read.
pub struct Build<'a, F: TowerField> {
    cs: &'a ConstraintSystem<F>,
}

impl<'a, F: TowerField> Build<'a, F> {
    pub fn new(cs: &'a ConstraintSystem<F>) -> Self {
        Self { cs }
    }
}

impl<'a, F: TowerField> Backend for Build<'a, F> {
    type Expr = Expr<'a, F>;

    fn constant(&mut self, coordinates: u128) -> Expr<'a, F> {
        self.cs.constant(F::from(coordinates))
    }

    fn add(&mut self, x: Expr<'a, F>, y: Expr<'a, F>) -> Expr<'a, F> {
        x + y
    }

    fn mul(&mut self, x: Expr<'a, F>, y: Expr<'a, F>) -> Expr<'a, F> {
        x * y
    }

    fn scale(&mut self, coordinates: u128, x: Expr<'a, F>) -> Expr<'a, F> {
        self.cs.scale(F::from(coordinates), x)
    }

    fn sum(&mut self, terms: &[Expr<'a, F>]) -> Expr<'a, F> {
        self.cs.sum(terms)
    }

    fn carry_out(
        &mut self,
        x: Expr<'a, F>,
        y: Expr<'a, F>,
        carry: Option<Expr<'a, F>>,
    ) -> Expr<'a, F> {
        int_arith::carry_out(x, y, carry)
    }

    fn borrow_out(
        &mut self,
        x: Expr<'a, F>,
        y: Expr<'a, F>,
        borrow: Option<Expr<'a, F>>,
    ) -> Expr<'a, F> {
        int_arith::borrow_out(self.cs, x, y, borrow)
    }

    fn schoolbook_mul(
        &mut self,
        x: &[Expr<'a, F>],
        y: &[Expr<'a, F>],
        product: &[Expr<'a, F>],
        scratch: Schoolbook<'_, Expr<'a, F>>,
    ) {
        let witness = SchoolbookMulWitness {
            pp0: scratch.pp0,
            sums: scratch.sums,
            carries: scratch.carries,
        };

        int_arith::schoolbook_mul(self.cs, x, y, product, &witness);
    }

    fn constrain(&mut self, label: &'static str, x: Expr<'a, F>) {
        self.cs.constrain_named(label, x);
    }
}

impl<'a, F: TowerField> Trace for Build<'a, F> {
    fn col(&mut self, column: usize) -> Expr<'a, F> {
        self.cs.col(column)
    }

    fn next(&mut self, column: usize) -> Expr<'a, F> {
        self.cs.next(column)
    }

    fn roots(&self) -> usize {
        self.cs.num_roots()
    }
}

/// Which faces of one value its readers take. The word face is the
/// value as one field element, the bit face its bits, one cell each.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Need {
    pub word: bool,
    pub bits: bool,
}

/// One operand's faces as backend expressions, bits lowest first.
/// When `word` is absent, entries pack the word from the bits.
/// Entries assume the word face packs exactly these bits,
/// each 0 or 1, and that field word lies in its own tower.
#[derive(Clone, Copy)]
pub struct Faces<'f, E> {
    pub word: Option<E>,
    pub bits: &'f [E],
}

/// Rows the checks of one entry hold on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gating<E> {
    /// Every row, the checks ungated.
    Always,

    /// No row, the checks dropped and each cell they
    /// pin off their gate held at zero on every row.
    Never,

    /// Rows where this bit holds 1.
    Bit(E),
}

/// Label every root of one entry carries, and the gate its checks hold under.
#[derive(Clone, Copy)]
pub struct Roots<E> {
    pub label: &'static str,
    pub gate: Gating<E>,
}

/// Result faces one entry writes. Callers keep one and
/// hand it to each entry in turn, which clears it first.
pub struct Out<E> {
    pub word: Option<E>,
    pub bits: Vec<E>,

    checks: Vec<E>,
}

impl<E> Default for Out<E> {
    fn default() -> Self {
        Self {
            word: None,
            bits: Vec::new(),
            checks: Vec::new(),
        }
    }
}

/// One operand's value for the witness, held as tower coordinates,
/// which for words are their bits. `width` is the operand's bit width.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Zeroize)]
pub struct Operand {
    pub value: u128,
    pub width: u8,
}

/// One argument of staged node, as `entry` sorts it into operands and static amounts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    /// Term of this type.
    Term(Scalar),

    /// Constant of this type.
    Constant(Scalar),

    /// Static integer, read as amount or bound by ops
    /// that take one, and as constant operand by the rest.
    Int(u128),
}

/// Group of committed cells, the unit that `fill` writes one value for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cell {
    /// This many bit cells, packed lowest first into the group's value.
    Bits(u8),

    /// One cell holding this tower field's element.
    Field(Tower),
}

/// Polynomial degrees one entry produces, of its result, of its
/// highest constraint and of its highest check before its gate,
/// zero where it emits none. Layout fits each to the budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Degree {
    pub result: u32,
    pub constraints: u32,
    pub checks: u32,
}

/// Mismatch between entry and what its caller handed it,
/// refused before any constraint or degree comes out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// Operand faces or degrees counted other than `operands()`.
    Count { expected: u8, got: usize },

    /// Operand missing face that `reads` names,
    /// or with bit face of other than its width.
    Face { operand: usize },

    /// Slice pieces whose bits sum to other than their total.
    Pieces { expected: u16, got: usize },

    /// Result faces asked beyond what `gives()` builds.
    Need,

    /// Cells counted other than the bits and elements of `cells()`.
    Cells { expected: usize, got: usize },
}

/// One row of the primitive table, one op on operands of one type.
/// Its semantics is the evaluator's builtin of the same name,
/// and the row holds the constraints and witness that match it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    lowering: Lowering,
    result: Scalar,
    operand: Scalar,
    operands: u8,
    widths: [u8; 3],
}

impl Entry {
    /// How many leading arguments of the node are operands. Static
    /// amounts and bounds, where the op takes them, come after.
    pub fn operands(self) -> usize {
        usize::from(self.operands)
    }

    /// Counts the bits operand `operand` holds, the length of its bit
    /// face, a static integer operand taking the width the op gives it.
    pub fn operand_width(self, operand: usize) -> u8 {
        self.widths[operand]
    }

    /// Faces of operand `operand` this entry needs to produce
    /// result faces `need`. Layout expands exactly those faces.
    pub fn reads(self, operand: usize, need: Need) -> Need {
        let word = Need {
            word: true,
            bits: false,
        };

        let bits = Need {
            word: false,
            bits: true,
        };

        match self.lowering {
            Lowering::Add { .. }
            | Lowering::Sub { .. }
            | Lowering::Negate { checked: false }
            | Lowering::Extreme { .. } => Need {
                word: need.word,
                bits: true,
            },
            Lowering::Negate { checked: true }
            | Lowering::Equal
            | Lowering::FieldAdd
            | Lowering::FieldMul
            | Lowering::Inverse
            | Lowering::Divide => word,
            Lowering::Mul { .. }
            | Lowering::Below { .. }
            | Lowering::Gate(Gate::And | Gate::Or)
            | Lowering::Index(_) => bits,
            Lowering::Gate(Gate::Xor) | Lowering::Not | Lowering::Widen => need,
            Lowering::Select => match operand {
                0 => word,
                _ => need,
            },
        }
    }

    /// Result faces this entry builds from its operands. Computed field
    /// elements read through bits commit, and layout expands their value.
    pub fn gives(self) -> Need {
        let bits = !matches!(
            self.lowering,
            Lowering::FieldAdd | Lowering::FieldMul | Lowering::Inverse | Lowering::Divide
        );

        Need { word: true, bits }
    }

    /// Whether the result is this entry's one committed cell,
    /// as `inv`'s is, which lets layout place the value in that cell.
    pub fn result_cell(self) -> bool {
        matches!(self.lowering, Lowering::Inverse)
    }

    /// Tells whether this entry writes checks, roots that
    /// hold only where its op runs, the rows its gate marks.
    pub fn checks(self) -> bool {
        matches!(
            self.lowering,
            Lowering::Add { checked: true }
                | Lowering::Sub { checked: true }
                | Lowering::Negate { checked: true }
                | Lowering::Mul { checked: true }
                | Lowering::Inverse
                | Lowering::Divide
        )
    }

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

    /// Degrees this entry produces when its operands have degrees
    /// `operands`, refused when they count other than `operands()`.
    /// Assembly compares them with the degree budget.
    pub fn degree(self, operands: &[u32]) -> Result<Degree, Refusal> {
        if operands.len() != self.operands() {
            return Err(Refusal::Count {
                expected: self.operands,
                got: operands.len(),
            });
        }

        let at = |index: usize| operands.get(index).copied().unwrap_or(0);

        let (x, y) = (at(0), at(1));
        let chain = x.max(1) + y.max(1);
        let wide = self.width() > 1;

        let (result, constraints) = match self.lowering {
            Lowering::Add { checked } | Lowering::Sub { checked } => match (wide, checked) {
                (true, _) => (x.max(y).max(1), chain),
                (false, true) => (x.max(y), x + y),
                (false, false) => (x.max(y), 0),
            },
            Lowering::Negate { checked: true } => (0, x),
            Lowering::Negate { checked: false } => match self.width() {
                1 => (x, 0),
                2 => (x.max(1), x.max(1)),
                _ => (x.max(1), 1 + x.max(1)),
            },
            Lowering::Mul { checked: true } => match wide {
                true => (1, 1 + x + y),
                false => (1, x + y),
            },
            Lowering::Mul { checked: false } => match self.width() {
                1 => (1, x + y),
                2 => ((x + y).max(1), x + y),
                _ => ((x + y).max(1), 1 + x + y),
            },
            Lowering::Below { .. } => match wide {
                true => (chain, chain),
                false => (x + y, 0),
            },
            Lowering::Extreme { .. } => match wide {
                true => (chain + x.max(y), chain),
                false => (x + y + x.max(y), 0),
            },
            Lowering::Equal => match wide {
                true => (1, (x.max(y) + 1).max(2)),
                false => (x.max(y), 0),
            },
            Lowering::Gate(Gate::Xor) | Lowering::FieldAdd => (x.max(y), 0),
            Lowering::Gate(_) | Lowering::FieldMul => (x + y, 0),
            Lowering::Not | Lowering::Widen | Lowering::Index(_) => {
                (operands.iter().copied().max().unwrap_or(0), 0)
            }
            Lowering::Select => (x + y.max(at(2)), 0),
            Lowering::Inverse => (1, x + 1),
            Lowering::Divide => (x + 1, y + 1),
        };

        let checks = match (self.checks(), self.lowering) {
            (false, _) => 0,
            (true, Lowering::Mul { .. }) => 1,
            (true, _) => constraints,
        };

        Ok(Degree {
            result,
            constraints,
            checks,
        })
    }

    /// Emits this entry's constraints, its checks last, and its result faces,
    /// and returns how many checks it wrote. Refuses operand faces short of
    /// `reads`, cells other than `cells()` counts and faces past `gives()`.
    pub fn constrain<B: Backend>(
        self,
        backend: &mut B,
        roots: Roots<B::Expr>,
        operands: &[Faces<'_, B::Expr>],
        cells: &[B::Expr],
        need: Need,
        out: &mut Out<B::Expr>,
    ) -> Result<usize, Refusal> {
        self.check(operands, cells, need)?;

        out.word = None;

        out.bits.clear();
        out.checks.clear();

        let mut site = Site {
            backend,
            roots,
            operands,
            cells,
            need,
            out,
        };

        match self.lowering {
            Lowering::Add { checked } => chain::sum(&mut site, false, checked),
            Lowering::Sub { checked } => chain::sum(&mut site, true, checked),
            Lowering::Negate { checked: true } => chain::zero(&mut site, self.width()),
            Lowering::Negate { checked: false } => chain::negate(&mut site),
            Lowering::Mul { checked: true } => chain::schoolbook(&mut site),
            Lowering::Mul { checked: false } => chain::truncated(&mut site),
            Lowering::Below { swap, flip } => chain::below(&mut site, swap, flip),
            Lowering::Extreme { max } => chain::extreme(&mut site, max),
            Lowering::Equal => inverse::equal(&mut site, self.width()),
            Lowering::Inverse => inverse::inverse(&mut site),
            Lowering::Divide => inverse::divide(&mut site),
            Lowering::Gate(gate) => linear::gate(&mut site, gate),
            Lowering::Not => linear::not(&mut site, self.width()),
            Lowering::Index(index) => linear::index(&mut site, index),
            Lowering::Widen => linear::widen(&mut site, width_of(self.result)),
            Lowering::Select => linear::select(&mut site, width_of(self.result)),
            Lowering::FieldAdd => linear::field_add(&mut site),
            Lowering::FieldMul => linear::field_mul(&mut site),
        }

        for &check in &out.checks {
            backend.constrain(roots.label, check);
        }

        Ok(out.checks.len())
    }

    /// Computes one row's witness, each committed group's value into
    /// `cells` and the result as tower coordinates. It runs on every
    /// row, branch-free over operand values and allocation-free.
    pub fn fill(self, operands: &[Operand], cells: &mut [u128]) -> u128 {
        let n = self.width();

        match self.lowering {
            Lowering::Add { .. } => chain::fill_sum(operands, cells, n, false),
            Lowering::Sub { .. } => chain::fill_sum(operands, cells, n, true),
            Lowering::Negate { checked: true } => 0,
            Lowering::Negate { checked: false } => chain::fill_negate(operands, cells, n),
            Lowering::Mul { checked: true } => chain::fill_schoolbook(operands, cells, n),
            Lowering::Mul { checked: false } => chain::fill_truncated(operands, cells, n),
            Lowering::Below { swap, flip } => chain::fill_below(operands, cells, n, swap, flip),
            Lowering::Extreme { max } => chain::fill_extreme(operands, cells, n, max),
            Lowering::Equal => inverse::fill_equal(operands, cells, self.tower(), n),
            Lowering::Inverse => inverse::fill_inverse(operands, cells, self.tower()),
            Lowering::Divide => inverse::fill_divide(operands, cells, self.tower()),
            Lowering::Gate(gate) => linear::fill_gate(operands, gate),
            Lowering::Not => linear::fill_not(operands, n),
            Lowering::Index(index) => linear::fill_index(operands, index),
            Lowering::Widen => operands[0].value,
            Lowering::Select => linear::fill_select(operands),
            Lowering::FieldAdd => operands[0].value ^ operands[1].value,
            Lowering::FieldMul => linear::fill_field_mul(operands, self.tower()),
        }
    }

    fn width(self) -> u8 {
        width_of(self.operand)
    }

    fn tower(self) -> Tower {
        match self.operand {
            Scalar::Field(tower) => tower,
            _ => tower_of(self.width()),
        }
    }

    fn groups(self) -> usize {
        let n = usize::from(self.width());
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
        let n = self.width();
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

    fn check<E>(self, operands: &[Faces<'_, E>], cells: &[E], need: Need) -> Result<(), Refusal> {
        if operands.len() != self.operands() {
            return Err(Refusal::Count {
                expected: self.operands,
                got: operands.len(),
            });
        }

        let gives = self.gives();

        if (need.word && !gives.word) || (need.bits && !gives.bits) {
            return Err(Refusal::Need);
        }

        let short = match self.lowering {
            Lowering::Index(Index::Slice { .. }) => {
                operands.iter().position(|faces| faces.bits.is_empty())
            }
            _ => operands.iter().enumerate().position(|(at, faces)| {
                let read = self.reads(at, need);
                let whole = faces.bits.len() == usize::from(self.widths[at]);

                (read.bits && !whole) || (read.word && faces.word.is_none() && !whole)
            }),
        };

        match (short, self.lowering) {
            (Some(operand), _) => Err(Refusal::Face { operand }),
            (None, Lowering::Index(Index::Slice { total, .. })) => {
                let got = operands.iter().map(|faces| faces.bits.len()).sum();
                match got == usize::from(total) {
                    true => Ok(()),
                    false => Err(Refusal::Pieces {
                        expected: total,
                        got,
                    }),
                }
            }
            (None, _) => Ok(()),
        }?;

        let expected = self
            .cells()
            .map(|cell| match cell {
                Cell::Bits(width) => usize::from(width),
                Cell::Field(_) => 1,
            })
            .sum();

        match cells.len() == expected {
            true => Ok(()),
            false => Err(Refusal::Cells {
                expected,
                got: cells.len(),
            }),
        }
    }
}

/// How one op becomes constraints, the case `constrain` and `fill` dispatch on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lowering {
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

    /// Same element in wider type.
    Widen,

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
enum Gate {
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
enum Index {
    /// Bits moved toward the top by this many places, zeros below.
    Shl(u8),

    /// Bits moved toward the bottom by this many places, zeros above.
    Shr(u8),

    /// Bits rotated toward the top by this many places.
    Rotl(u8),

    /// Bits rotated toward the bottom by this many places.
    Rotr(u8),

    /// Bits `from` to `to` of operands laid end to end, the first
    /// lowest, out of `total` bits the operands hold together.
    Slice { from: u16, to: u16, total: u16 },

    /// One bit at this place.
    Bit(u8),
}

/// State of one `constrain` call, shared by the lowering functions.
struct Site<'s, 'f, B: Backend> {
    backend: &'s mut B,
    roots: Roots<B::Expr>,
    operands: &'s [Faces<'f, B::Expr>],
    cells: &'s [B::Expr],
    need: Need,
    out: &'s mut Out<B::Expr>,
}

impl<B: Backend> Site<'_, '_, B> {
    /// Adds constraint `x = 0` under the entry's label.
    fn hold(&mut self, x: B::Expr) {
        self.backend.constrain(self.roots.label, x);
    }

    /// Adds check `x = 0`, times the gate where `roots` holds one.
    fn check(&mut self, x: B::Expr) {
        let held = match self.roots.gate {
            Gating::Always => x,
            Gating::Never => return,
            Gating::Bit(gate) => self.backend.mul(gate, x),
        };

        self.out.checks.push(held);
    }

    /// Holds `cell` at zero where the gate is off, the rows
    /// its check skips, which would otherwise leave it free.
    fn zero_off(&mut self, cell: B::Expr) {
        match self.roots.gate {
            Gating::Always => {}
            Gating::Never => self.hold(cell),
            Gating::Bit(gate) => {
                let one = self.backend.constant(1);
                let off = self.backend.add(one, gate);
                let held = self.backend.mul(off, cell);

                self.hold(held);
            }
        }
    }

    /// Hands the caller the faces it asked for, built from result bits `bits`.
    fn give(&mut self, bits: &[B::Expr]) {
        if self.need.word {
            self.out.word = Some(pack(self.backend, bits));
        }

        if self.need.bits {
            self.out.bits.extend_from_slice(bits);
        }
    }

    /// Hands one-bit result to the caller, whose word face and only bit are one expression.
    fn give_bit(&mut self, bit: B::Expr) {
        if self.need.word {
            self.out.word = Some(bit);
        }

        if self.need.bits {
            self.out.bits.push(bit);
        }
    }
}

/// Looks up the row for staged node of op `op`,
/// result type `ty` and arguments `inputs`. `None`
/// means the op has no constraint form on these types.
pub fn entry(op: Op, ty: Scalar, inputs: &[Input]) -> Option<Entry> {
    let held = inputs.iter().all(|input| match *input {
        Input::Term(scalar) | Input::Constant(scalar) => fits(scalar),
        Input::Int(_) => true,
    });

    if !held || !fits(ty) {
        return None;
    }

    let operand = operand_of(inputs)?;

    let (lowering, operands) = match op {
        Op::Select => select(ty, inputs)?,
        Op::Prim(name) => lowering(name, ty, operand, inputs)?,
        _ => return None,
    };

    let typed = match lowering {
        Lowering::Below { .. } | Lowering::Equal | Lowering::Index(Index::Bit(_)) => {
            ty == Scalar::Word(1)
        }
        Lowering::Index(Index::Slice { .. }) | Lowering::Widen | Lowering::Select => true,
        _ => ty == operand,
    };

    let int = match lowering {
        Lowering::Select => width_of(ty),
        _ => width_of(operand),
    };

    let mut widths = [0; 3];
    for (width, input) in widths.iter_mut().zip(inputs) {
        *width = match *input {
            Input::Term(scalar) | Input::Constant(scalar) => width_of(scalar),
            Input::Int(_) => int,
        };
    }

    typed.then_some(Entry {
        lowering,
        result: ty,
        operand,
        operands,
        widths,
    })
}

/// Takes the word face of operand `faces`, packing
/// it from its bits when the caller gave none.
pub(crate) fn word_of<B: Backend>(backend: &mut B, faces: Faces<'_, B::Expr>) -> B::Expr {
    match faces.word {
        Some(word) => word,
        None => pack(backend, faces.bits),
    }
}

/// Lowering of builtin `name` on these arguments, with
/// the count of leading arguments that are operands.
fn lowering(name: &str, ty: Scalar, operand: Scalar, inputs: &[Input]) -> Option<(Lowering, u8)> {
    let n = width_of(operand);

    let int_at = |at: usize| match inputs.get(at) {
        Some(Input::Int(value)) => Some(*value),
        _ => None,
    };

    let same = inputs.iter().all(|input| match *input {
        Input::Term(scalar) | Input::Constant(scalar) => joins(scalar, operand),
        Input::Int(_) => true,
    });

    if name != "slice" && !same {
        return None;
    }

    let binary = |lowering| Some((lowering, 2));

    match (name, operand, inputs.len()) {
        ("+%", Scalar::Word(_), 2) => binary(Lowering::Add { checked: false }),
        ("+" | "inc", Scalar::Word(_), 2) => binary(Lowering::Add { checked: true }),
        ("-%", Scalar::Word(_), 2) => binary(Lowering::Sub { checked: false }),
        ("-" | "dec", Scalar::Word(_), 2) => binary(Lowering::Sub { checked: true }),
        ("-%", Scalar::Word(_), 1) => Some((Lowering::Negate { checked: false }, 1)),
        ("-", Scalar::Word(_), 1) => Some((Lowering::Negate { checked: true }, 1)),
        ("*", Scalar::Word(_), 2) => binary(Lowering::Mul { checked: true }),
        ("*%", Scalar::Word(_), 2) => binary(Lowering::Mul { checked: false }),
        ("<", Scalar::Word(_), 2) => binary(Lowering::Below {
            swap: false,
            flip: false,
        }),
        (">", Scalar::Word(_), 2) => binary(Lowering::Below {
            swap: true,
            flip: false,
        }),
        ("<=", Scalar::Word(_), 2) => binary(Lowering::Below {
            swap: true,
            flip: true,
        }),
        (">=", Scalar::Word(_), 2) => binary(Lowering::Below {
            swap: false,
            flip: true,
        }),
        ("max", Scalar::Word(_), 2) => binary(Lowering::Extreme { max: true }),
        ("min", Scalar::Word(_), 2) => binary(Lowering::Extreme { max: false }),
        ("=", Scalar::Word(_) | Scalar::Field(_), 2) => binary(Lowering::Equal),
        ("and" | "bit-and", Scalar::Word(_), 2) => binary(Lowering::Gate(Gate::And)),
        ("or" | "bit-or", Scalar::Word(_), 2) => binary(Lowering::Gate(Gate::Or)),
        ("xor" | "bit-xor", Scalar::Word(_), 2) => binary(Lowering::Gate(Gate::Xor)),
        ("not", Scalar::Word(_), 1) => Some((Lowering::Not, 1)),
        ("shl" | "bit-shift-left", Scalar::Word(_), 2) => {
            let by = int_at(1)?.min(u128::from(n)) as u8;

            Some((Lowering::Index(Index::Shl(by)), 1))
        }
        ("shr" | "bit-shift-right", Scalar::Word(_), 2) => {
            let by = int_at(1)?.min(u128::from(n)) as u8;

            Some((Lowering::Index(Index::Shr(by)), 1))
        }
        ("rotl", Scalar::Word(_), 2) => {
            let by = (int_at(1)? % u128::from(n)) as u8;

            Some((Lowering::Index(Index::Rotl(by)), 1))
        }
        ("rotr", Scalar::Word(_), 2) => {
            let by = (int_at(1)? % u128::from(n)) as u8;

            Some((Lowering::Index(Index::Rotr(by)), 1))
        }
        ("bit", Scalar::Word(_) | Scalar::Field(_), 2) => {
            let at = int_at(1)?;

            (at < u128::from(n)).then_some((Lowering::Index(Index::Bit(at as u8)), 1))
        }
        ("slice", _, count @ 3..) => {
            let pieces = count - 2;
            let (from, to) = (int_at(pieces)?, int_at(pieces + 1)?);

            let mut total = 0u128;
            for input in &inputs[..pieces] {
                match *input {
                    Input::Term(scalar) | Input::Constant(scalar) => {
                        total += u128::from(width_of(scalar));
                    }
                    Input::Int(_) => return None,
                }
            }

            let fits = from < to && to <= total && to - from == u128::from(width_of(ty));

            fits.then_some((
                Lowering::Index(Index::Slice {
                    from: u16::try_from(from).ok()?,
                    to: u16::try_from(to).ok()?,
                    total: u16::try_from(total).ok()?,
                }),
                u8::try_from(pieces).ok()?,
            ))
        }
        ("as", _, 1) => {
            let widens = match (operand, ty) {
                (Scalar::Word(from), Scalar::Word(to)) => from <= to,
                (Scalar::Word(1), Scalar::Field(_)) => true,
                (Scalar::Field(from), Scalar::Field(to)) => from.bits() <= to.bits(),
                _ => false,
            };

            widens.then_some((Lowering::Widen, 1))
        }
        ("+" | "-" | "+%" | "-%" | "inc" | "dec" | "xor" | "bit-xor", Scalar::Field(_), 2) => {
            binary(Lowering::FieldAdd)
        }
        ("*" | "*%", Scalar::Field(_), 2) => binary(Lowering::FieldMul),
        ("/", Scalar::Field(_), 2) => binary(Lowering::Divide),
        ("inv", Scalar::Field(_), 1) => Some((Lowering::Inverse, 1)),
        _ => None,
    }
}

/// Lowering of `if` on witness bit, valid when each
/// arm has type `ty` or is bit beside field `ty`.
fn select(ty: Scalar, inputs: &[Input]) -> Option<(Lowering, u8)> {
    let arm = |input: &Input| match *input {
        Input::Term(scalar) | Input::Constant(scalar) => joins(scalar, ty),
        Input::Int(_) => true,
    };

    match inputs {
        [Input::Term(Scalar::Word(1)), x, y] if arm(x) && arm(y) => Some((Lowering::Select, 3)),
        _ => None,
    }
}

/// Type the operands of `inputs` meet in, the field where
/// bit meets one as the evaluator's `meet` decides, or
/// `None` when every input is constant or static integer.
fn operand_of(inputs: &[Input]) -> Option<Scalar> {
    let first = inputs.iter().find_map(|input| match *input {
        Input::Term(scalar) => Some(scalar),
        Input::Constant(_) | Input::Int(_) => None,
    })?;

    let field = inputs.iter().find_map(|input| match *input {
        Input::Term(scalar @ Scalar::Field(_)) | Input::Constant(scalar @ Scalar::Field(_)) => {
            Some(scalar)
        }
        Input::Term(_) | Input::Constant(_) | Input::Int(_) => None,
    });

    Some(field.unwrap_or(first))
}

/// Whether operand of type `scalar` meets type `operand`
/// the way `meet` lets it, as same type or bit beside field.
fn joins(scalar: Scalar, operand: Scalar) -> bool {
    scalar == operand || (scalar == Scalar::Word(1) && matches!(operand, Scalar::Field(_)))
}

/// Whether the table's arithmetic holds values of `scalar`,
/// words of 1 to 64 bits and fields its `u8` widths count.
fn fits(scalar: Scalar) -> bool {
    match scalar {
        Scalar::Word(width) => (1..=64).contains(&width),
        Scalar::Field(tower) => u8::try_from(tower.bits()).is_ok(),
        Scalar::Int(_) => false,
    }
}

/// Width of `scalar` in bits. Integers whose width inference left open count as zero.
fn width_of(scalar: Scalar) -> u8 {
    match scalar {
        Scalar::Word(width) => width,
        Scalar::Field(tower) => tower.bits() as u8,
        Scalar::Int(_) => 0,
    }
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

/// Word face built from bit faces `bits`, lowest first,
/// as the sum of each bit times the constant of its place.
fn pack<B: Backend>(backend: &mut B, bits: &[B::Expr]) -> B::Expr {
    match bits {
        [] => backend.constant(0),
        [bit] => *bit,
        _ => {
            let mut terms = Vec::with_capacity(bits.len());
            for (place, &bit) in bits.iter().enumerate() {
                match place {
                    0 => terms.push(bit),
                    _ => terms.push(backend.scale(1 << place, bit)),
                }
            }

            backend.sum(&terms)
        }
    }
}

/// Selects `x` where bit `c` holds 1 and `y` where it holds 0, as `y + c·(x + y)`.
fn choose<B: Backend>(backend: &mut B, c: B::Expr, x: B::Expr, y: B::Expr) -> B::Expr {
    let diff = backend.add(x, y);
    let lift = backend.mul(c, diff);

    backend.add(y, lift)
}

/// Mask of the low `width` bits. Widths of 128 and more
/// give all ones, where the plain shift would overflow.
fn mask(width: u32) -> u128 {
    match width {
        128.. => u128::MAX,
        _ => (1 << width) - 1,
    }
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
