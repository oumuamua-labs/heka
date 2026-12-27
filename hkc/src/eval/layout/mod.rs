// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod bind;
mod demand;
mod place;
mod text;

pub(super) mod fault;

pub use text::Text;

use std::collections::BTreeMap;

use fault::LayoutFault;
use heka_rt::field::Limbs;
use heka_rt::shape::range;

use super::fault::{Error, Result};
use super::prim::{Entry, Need, Refusal};
use super::schedule::Schedule;
use super::stage::{Rows, Staged};
use super::term::Op;
use super::{Interpreter, VarId};
use crate::source::Span;

/// Bindings that `^{:store :views}` attaches to, as refusals name them.
pub(crate) const PINNED: &str = "name of circuit or table parameter, or of loop binding";

/// What `^{:store :views}` expects of binding that stays static or fixed.
pub(crate) const WITNESS: &str = "witness binding";

/// Highest degree any root reaches, its gate counted.
pub(super) const BUDGET: u32 = 3;

/// Terms one committed cell is worth, the saving past which layout cuts
/// a shared node where its table's `:budget` sets no `:terms-per-cell`.
/// gf128 chains tie at 28 in both proving modes, faster at 54 and 238.
pub(super) const TERMS_PER_CELL: u32 = 28;

/// Column type of one committed column, bit columns aside, which `ControlBits` holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Storage {
    B8,
    B16,
    B32,
    B64,
    B128,
}

impl Storage {
    pub fn bits(self) -> u32 {
        match self {
            Self::B8 => 8,
            Self::B16 => 16,
            Self::B32 => 32,
            Self::B64 => 64,
            Self::B128 => 128,
        }
    }

    pub fn bytes(self) -> u32 {
        self.bits() / 8
    }
}

/// One entry of table's expander, in the order hekate's expander takes them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expansion {
    /// `count` columns that constraints read whole.
    PassThrough { count: u32, storage: Storage },

    /// `count` columns, `B8` to `B64`, that constraints read bit by bit.
    ExpandBits { count: u32, storage: Storage },

    /// Whole view of `count` columns committed from physical column
    /// `start`, all inside one earlier entry that commits them.
    ReusePassThrough { start: u32, count: u32 },

    /// `count` bit columns holding fixed selectors and fixed bits.
    ControlBits { count: u32 },
}

impl Expansion {
    fn physical(self) -> u32 {
        match self {
            Self::PassThrough { count, .. }
            | Self::ExpandBits { count, .. }
            | Self::ControlBits { count } => count,
            Self::ReusePassThrough { .. } => 0,
        }
    }

    fn virtuals(self) -> u32 {
        match self {
            Self::ExpandBits { count, storage } => count * storage.bits(),
            Self::PassThrough { count, .. }
            | Self::ReusePassThrough { count, .. }
            | Self::ControlBits { count } => count,
        }
    }

    fn bytes(self) -> u32 {
        match self {
            Self::PassThrough { count, storage } | Self::ExpandBits { count, storage } => {
                count * storage.bytes()
            }
            Self::ControlBits { count } => count,
            Self::ReusePassThrough { .. } => 0,
        }
    }
}

/// Rows one band marks in each block of its table:
/// offsets `from` to `to` of each iteration of loop `scope`, or of
/// the block where `scope` is none, on the iterations `rows` marks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Band {
    pub(super) scope: Option<u32>,
    pub(super) rows: Rows,
    pub(super) from: u32,
    pub(super) to: u32,
}

/// Rows one gated root holds on: the bit of one selector,
/// or no bit where the selector marks every row or none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Gate {
    /// Every row of the table, the root ungated.
    Always,

    /// No row, the root dropped.
    Never,

    /// The rows the control bit of selector `selector` marks.
    Bit(u32),
}

/// Gates the roots of one node hold on.
#[derive(Clone, Copy, Debug)]
pub(super) struct Gates {
    /// Rows its checks hold on, the rows where it runs.
    pub(super) check: Gate,

    /// Rows its definition holds on, its own where it is read later.
    pub(super) define: Gate,

    /// Rows its copy root carries it from onto the next.
    pub(super) copy: Gate,

    /// Rows its value lives on, its pin holding it at zero elsewhere.
    pub(super) live: Lives,
}

/// Rows one committed value lives on, its pin
/// holding it at zero on every other row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Lives {
    /// Rows of one gate, unpinned where it marks every row.
    Gate(Gate),

    /// Rows either of two planned selectors marks, which
    /// take no bit of their own, `disjoint` where no row
    /// holds both and the pin stays at degree 2.
    Either {
        first: u32,
        second: u32,
        disjoint: bool,
    },
}

/// Selectors of the rows one call or one called table emits on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Ports {
    /// `args` and `ret` services, each one where it has keys.
    Args { args: Option<u32>, ret: Option<u32> },

    /// One `:pair` service carrying the arguments, then the result.
    Pair(Option<u32>),
}

/// Source of one state's value on its loop's opening row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Start {
    /// Seed root tying it to the value it starts at.
    Seed,

    /// Boundary pin of its literal start,
    /// its loop running once in the main table.
    Bound,

    /// Opening cells holding its `:pair` argument,
    /// which the response binds there.
    Opened,
}

/// Side of one of the two readers of one tape slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Role {
    /// Reader whose cell the tape takes the slot's value from.
    Holder,

    /// Reader whose cell the bus holds equal to the holder's.
    Follower,
}

/// Number that one of the three opening slots
/// of bind's key holds on each of its emits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Number {
    /// Row of the emit.
    Row,

    /// One constant on every emit.
    Constant(u128),

    /// Value that link column of the bind's table, named by its
    /// place among those of every table, holds on the emit's row.
    Link(u32),
}

/// Endpoint of table `table` binding `node` of the main table, stream or
/// input, by the cell of `cell` on tape slots another reader reads too.
/// Stream emits on `count` iterations from `first` in steps of `step`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Bind {
    pub(super) node: u32,
    pub(super) table: u32,
    pub(super) cell: u32,
    pub(super) role: Role,
    pub(super) first: u32,
    pub(super) step: u32,
    pub(super) count: u32,

    /// Row of its first emit.
    pub(super) row: u32,

    /// Rows from each emit to the next.
    pub(super) rows: u32,

    /// Holder's row, follower's row and channel its key
    /// opens with on each emit, before the node's value.
    pub(super) key: [Number; 3],
}

/// Link column of table `table`. It is fixed, on the row of every emit
/// that reads it, to the row the other reader reads the same slot on.
#[derive(Clone, Debug)]
pub(super) struct Link {
    pub(super) table: u32,
    pub(super) rows: BTreeMap<u32, u32>,
}

/// Blocks of table that one selector holds its rows in,
/// `count` of them from `first` in steps of `step`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Blocks {
    pub(super) first: u32,
    pub(super) step: u32,
    pub(super) count: u32,
}

/// Selectors of every table, each one range of bands,
/// and the gate every gated root of the schedule holds on.
#[derive(Debug, Default)]
pub(super) struct Selection {
    pub(super) bands: Vec<Band>,
    pub(super) selectors: Vec<(u32, u32)>,

    /// Range of `spans` each selector holds 1 on, one
    /// selector per set of rows whatever bands ask it.
    pub(super) covers: Vec<(u32, u32)>,

    /// First and last row of each run of ones in one block,
    /// sorted and disjoint within the range of one selector.
    pub(super) spans: Vec<(u32, u32)>,

    pub(super) tables: Vec<(u32, u32)>,
    pub(super) nodes: Vec<Gates>,
    pub(super) paths: Vec<Gate>,
    pub(super) openings: Vec<Gate>,
    pub(super) effects: Vec<Gate>,
    pub(super) calls: Vec<Gate>,
    pub(super) requests: Vec<Ports>,

    /// Selectors each table answers its callers on, by table.
    pub(super) answers: Vec<Ports>,

    /// Whether bus counts emits over each selector,
    /// which keeps its shape bounded at any height.
    pub(super) ordered: Vec<bool>,

    /// Source of each state's value on its loop's opening row.
    pub(super) starts: Vec<Start>,

    /// Stream node, element and the gate of the root
    /// tying them on the row of the element's iteration.
    pub(super) ties: Vec<(u32, u32, Gate)>,

    /// Blocks each selector holds its rows in, none for every block.
    pub(super) blocks: Vec<Option<Blocks>>,

    /// Binds of every table, each table's in the order of its endpoints.
    pub(super) binds: Vec<Bind>,

    /// Selector of the rows each bind emits on.
    pub(super) bound: Vec<u32>,

    /// Link columns of every table, which `Number::Link` names by place.
    pub(super) links: Vec<Link>,
}

/// Coefficients of each fixed column tables read, one per bit of
/// its one-hot family, and the rows of one run each loop's clock marks.
#[derive(Debug)]
struct Families {
    values: Vec<Limbs>,
    ranges: Vec<(u32, u32)>,
    rides: Vec<bool>,
    offsets: Vec<u32>,
    clocks: Vec<(u32, u32)>,
}

impl Families {
    fn clock(&mut self, staged: &Staged, owner: u32, offsets: &[u32], riders: &[u32]) {
        let start = self.offsets.len() as u32;

        self.offsets.extend_from_slice(offsets);

        self.clocks[owner as usize] = (start, offsets.len() as u32);

        for &column in riders {
            let first = self.values.len() as u32;
            let values = offsets.iter().map(|&row| staged.value(column, row));

            self.values.extend(values);

            self.ranges[column as usize] = (first, offsets.len() as u32);
            self.rides[column as usize] = true;
        }
    }

    fn record(&mut self, staged: &Staged, column: u32) -> u32 {
        let values = distinct(staged, column);
        let (start, count) = (self.values.len() as u32, values.len() as u32);

        self.values.extend(values);

        self.ranges[column as usize] = (start, count);

        count
    }

    fn of(&self, column: u32) -> &[Limbs] {
        &self.values[range(self.ranges[column as usize])]
    }
}

/// Storage and faces pinned on one binding by `^{:store :views}`,
/// each beside its key's span. `binding` is the name's span, which
/// every leaf it binds carries, `at` and `key` the first key's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Override {
    pub(crate) binding: Span,
    pub(crate) at: Span,
    pub(crate) key: &'static str,
    pub(crate) store: Option<(Storage, Span)>,
    pub(crate) views: Option<(Need, Span)>,
}

/// `^{:budget {:bytes-per-row bytes :terms-per-cell terms}}`,
/// either key or both, on the definition of `var`'s table,
/// `key` the span of its `:budget` key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Budget {
    pub(crate) var: VarId,
    pub(crate) bytes: Option<u32>,
    pub(crate) terms: Option<u32>,
    pub(crate) key: Span,
}

/// What one expander entry holds, in the order it holds them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Holder {
    /// Value of node `node`, which its readers take through faces
    /// `need`, its place decided by the author where `forced`.
    Value { node: u32, need: Need, forced: bool },

    /// The `count` cells that the entry of node `node` commits here.
    Cells { node: u32, count: u32 },

    /// Fixed column `column` of the staged graph.
    Column { column: u32 },

    /// Control bit of selector `selector`, one on the rows its bands mark.
    Gate { selector: u32 },

    /// One-hot bits of fixed column `column`, one per distinct nonzero value.
    OneHot { column: u32, count: u32 },

    /// Clock of loop `owner`, one bit per row of its run where
    /// fixed column riding the clock holds nonzero value.
    Clock { owner: u32, count: u32 },

    /// Whole column of `node`, two for `gf256`, defined as the packing of its bits.
    Packed { node: u32 },

    /// Bits of witness arena or column past its values, held at zero by one root.
    Tail { count: u32 },

    /// Bits of fixed arena or fixed word that no value uses, fixed at zero.
    Zero { count: u32 },

    /// Link column `column` of the table, fixed on the row of each emit
    /// that reads it to the row the other reader reads the slot on.
    Link { column: u32 },
}

impl Holder {
    /// Counts the columns it takes in pass-through entry,
    /// low half first for each `gf256` value it holds.
    pub(super) fn columns(self, staged: &Staged) -> u32 {
        match self {
            Self::Value { node, .. } | Self::Packed { node } => {
                staged.nodes()[node as usize].ty.limbs()
            }
            Self::Column { column } => staged.columns()[column as usize].ty.limbs(),
            Self::Cells { count, .. } => count,
            Self::Gate { .. }
            | Self::OneHot { .. }
            | Self::Clock { .. }
            | Self::Tail { .. }
            | Self::Zero { .. }
            | Self::Link { .. } => 1,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Plan {
    expansions: (u32, u32),
    physical: u32,
    virtuals: u32,
    bytes: u32,
}

/// Physical columns of every table of one schedule, each expander
/// entry with the values, cells and fixed columns it holds, and
/// for each node its entry, the faces its readers take, whether it
/// commits or folds into its assertion, and the degree it reaches.
#[derive(Debug)]
pub struct Layout {
    schedule: Schedule,
    plans: Vec<Plan>,
    expansions: Vec<Expansion>,
    held: Vec<(u32, u32)>,
    holders: Vec<Holder>,
    selection: Selection,
    entries: Vec<Option<Entry>>,
    needs: Vec<Need>,
    commits: Vec<bool>,
    asserted: Vec<bool>,
    degrees: Vec<u32>,
    crosses: Vec<bool>,
    families: Families,
}

impl Layout {
    /// Shows the layout as Heka data, one record per table
    /// followed by one per expander entry of the table.
    pub fn render<'a>(&'a self, interp: &'a Interpreter) -> Text<'a> {
        Text {
            layout: self,
            interp,
        }
    }

    /// Expander entries of table `table`, in staging's table order,
    /// as hekate's expander takes them, `None` past the last table.
    pub fn expansions(&self, table: usize) -> Option<&[Expansion]> {
        let plan = self.plans.get(table)?;

        Some(&self.expansions[range(plan.expansions)])
    }

    /// Counts the bytes one row of `table` takes in its trace.
    pub(super) fn bytes(&self, table: usize) -> u32 {
        self.plans[table].bytes
    }

    /// Counts the virtual columns of `table`, its expander's width.
    pub(super) fn virtuals(&self, table: usize) -> u32 {
        self.plans[table].virtuals
    }

    pub(super) fn schedule(&self) -> &Schedule {
        &self.schedule
    }

    pub(super) fn selection(&self) -> &Selection {
        &self.selection
    }

    /// Lists the expander entries of table `table` with what each holds.
    pub(super) fn entries(&self, table: usize) -> impl Iterator<Item = (Expansion, &[Holder])> {
        range(self.plans[table].expansions)
            .map(|at| (self.expansions[at], &self.holders[range(self.held[at])]))
    }

    pub(super) fn entry(&self, node: u32) -> Option<Entry> {
        self.entries[node as usize]
    }

    pub(super) fn need(&self, node: u32) -> Need {
        self.needs[node as usize]
    }

    pub(super) fn commits(&self, node: u32) -> bool {
        self.commits[node as usize]
    }

    /// Tells whether `=` node `node` folds into the one assertion
    /// reading it, which then holds its operands equal.
    pub(super) fn asserted(&self, node: u32) -> bool {
        self.asserted[node as usize]
    }

    /// Gives the degree node `node` reaches, 1 where it commits.
    pub(super) fn degree(&self, node: u32) -> u32 {
        self.degrees[node as usize]
    }

    /// Tells whether node `node` is read on later row than its own.
    pub(super) fn crosses(&self, node: u32) -> bool {
        self.crosses[node as usize]
    }

    /// Lists the value each one-hot bit of fixed column `column` stands
    /// for, one per bit only where layout places it one-hot or clocked.
    pub(super) fn one_hot(&self, column: u32) -> &[Limbs] {
        self.families.of(column)
    }

    /// Lists the rows of one run each loop's clock marks, one per bit,
    /// with each loop's range among them, empty where unclocked.
    pub(super) fn clocks(&self) -> (&[u32], &[(u32, u32)]) {
        (&self.families.offsets, &self.families.clocks)
    }

    /// Tells whether fixed column `column` rides its loop's clock.
    pub(super) fn rides(&self, column: u32) -> bool {
        self.families.rides[column as usize]
    }
}

/// Lays out every table of `schedule`, refusing at
/// its span each witness op with no constraint form or
/// miscounted entry, each override it cannot honor and
/// each table past its budget.
pub(crate) fn layout(
    schedule: Schedule,
    overrides: &[Override],
    budgets: &[Budget],
) -> Result<Layout> {
    let demand = demand::Demand::new(&schedule, overrides, budgets)?;

    let cuts: Vec<u32> = schedule
        .staged()
        .tables()
        .iter()
        .map(|table| range(table.nodes).filter(|&at| demand.cuts[at]).count() as u32)
        .collect();

    let layout = place::place(schedule, demand);
    let tables = layout.schedule.staged().tables();

    for ((table, plan), &cut) in tables.iter().zip(&layout.plans).zip(&cuts) {
        let past = budgets.iter().find_map(|budget| match budget.bytes {
            Some(bytes) if budget.var == table.var && bytes < plan.bytes => {
                Some((bytes, budget.key))
            }
            _ => None,
        });

        if let Some((budget, key)) = past {
            let fault = LayoutFault::Budget {
                bytes: plan.bytes,
                budget,
                cuts: cut,
            };

            return Err(Error::from(fault).at(key));
        }
    }

    Ok(layout)
}

/// Gives the form that witness op `op` with an entry
/// comes from, as faults and constraint labels name it.
pub(super) fn form(op: Op) -> &'static str {
    match op {
        Op::Prim(name) => name,
        _ => "if",
    }
}

/// Gives the fault that entry of form `op` reports for `refusal`.
pub(super) fn entry_fault(op: &'static str, refusal: Refusal) -> LayoutFault {
    match refusal {
        Refusal::Count { .. } | Refusal::Cells { .. } | Refusal::Pieces { .. } => {
            LayoutFault::Miscount(op)
        }
        Refusal::Face { .. } | Refusal::Need => LayoutFault::Faces(op),
        Refusal::Shape(error) => LayoutFault::Shape { op, error },
    }
}

/// Lists the sorted distinct nonzero values of fixed column `column`.
fn distinct(staged: &Staged, column: u32) -> Vec<Limbs> {
    let mut values: Vec<Limbs> = staged
        .values(column)
        .filter(|&value| value != [0, 0])
        .collect();

    values.sort_unstable();
    values.dedup();

    values
}
