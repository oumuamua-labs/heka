// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod build;
mod slice;

pub(super) mod fault;
pub(super) mod shape;
pub(super) mod text;

use std::cmp::Reverse;
use std::fmt;
use std::mem;

use heka_rt::field::Limbs;
use heka_rt::shape::{Shape, Store, range};

use crate::diag::Diagnostic;
use crate::source::{SourceMap, Span};

use super::check::{Checked, EffectKind, Protocol};
use super::fault::{Error, Result};
use super::term::{Arg, Op, Phase, Scalar, Seed};
use super::value::{Field, Static, Word};
use super::{Interpreter, VarId};

use fault::StageFault;
use slice::Slice;

/// The index of no loop, term, node, constant or column.
const NONE: u32 = u32::MAX;

/// Circuit staged for one tuple of statics. Each table holds
/// one range of its nodes, and every range is start and length.
#[derive(Debug, Default, PartialEq)]
pub struct Staged {
    nodes: Vec<Node>,
    args: Vec<Arg>,
    consts: Vec<Constant>,
    tables: Vec<Table>,
    loops: Vec<Loop>,
    states: Vec<State>,
    paths: Vec<Path>,
    columns: Vec<Column>,
    store: Store<'static>,
    runs: Vec<(u32, u32)>,
    rows: Vec<u32>,
    calls: Vec<Call>,
    effects: Vec<Effect>,
    guards: Vec<(u32, Rows)>,
    strided: Vec<(u32, Strided)>,
}

impl Staged {
    /// Shows the staged graph as Heka data, which `read` reads back.
    pub fn render(
        &self,
        interp: &Interpreter,
        sources: &SourceMap,
    ) -> core::result::Result<String, Diagnostic> {
        text::render(self, interp, sources)
    }

    /// Reads back the graph `render` showed, against the
    /// interpreter that staged it and the sources it read.
    pub fn read(
        interp: &mut Interpreter,
        sources: &mut SourceMap,
        text: &str,
    ) -> core::result::Result<Self, Diagnostic> {
        text::read(interp, sources, text)
    }

    pub(super) fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    pub(super) fn args(&self) -> &[Arg] {
        &self.args
    }

    pub(super) fn tables(&self) -> &[Table] {
        &self.tables
    }

    pub(super) fn loops(&self) -> &[Loop] {
        &self.loops
    }

    pub(super) fn states(&self) -> &[State] {
        &self.states
    }

    pub(super) fn calls(&self) -> &[Call] {
        &self.calls
    }

    pub(super) fn consts(&self) -> &[Constant] {
        &self.consts
    }

    pub(super) fn paths(&self) -> &[Path] {
        &self.paths
    }

    pub(super) fn columns(&self) -> &[Column] {
        &self.columns
    }

    pub(super) fn effects(&self) -> &[Effect] {
        &self.effects
    }

    pub(super) fn stores(&self) -> (&Store<'static>, &[(u32, u32)], &[u32]) {
        (&self.store, &self.runs, &self.rows)
    }

    /// Gives the rows of its loop where witness node `node`
    /// runs, which its checks hold on and its free value
    /// arises on, every row for a node no fixed arm guards.
    pub(super) fn guard(&self, node: u32) -> Rows {
        match self.guards.binary_search_by_key(&node, |&(at, _)| at) {
            Ok(at) => self.guards[at].1,
            Err(_) => Rows::Every,
        }
    }

    /// Tells whether `rows` marks `iteration` of
    /// its loop, counted from the loop's first row.
    pub(super) fn marks(&self, rows: Rows, iteration: u32) -> bool {
        match rows {
            Rows::Every => true,
            Rows::Marked(column) => self.value(column, iteration) != [0, 0],
            Rows::Never => false,
        }
    }

    /// Gives the slots stream `node` reads off its table's
    /// tape, none for stream whose elements are nodes.
    pub(super) fn strided(&self, node: u32) -> Option<Strided> {
        let at = self
            .strided
            .binary_search_by_key(&node, |&(at, _)| at)
            .ok()?;

        Some(self.strided[at].1)
    }

    /// Values fixed column `column` stores for the rows its shape
    /// names, which every other row of its loop holds at zero.
    pub(super) fn values(&self, column: u32) -> impl Iterator<Item = Limbs> + '_ {
        let column = &self.columns[column as usize];

        let (Shape::Cadence { values, .. }
        | Shape::Segments { values, .. }
        | Shape::Sparse { values, .. }
        | Shape::Dense(values)) = column.shape;

        range(values).map(move |at| self.store.get(column.ty.pack(), at as u32))
    }

    /// Reads the value fixed column `column` holds on row
    /// `row` of its loop, counted from the loop's first row.
    pub(super) fn value(&self, column: u32, row: u32) -> Limbs {
        let column = &self.columns[column as usize];
        let stores = (&self.store, self.runs.as_slice(), self.rows.as_slice());

        column.shape.at(column.ty.pack(), stores, row)
    }

    /// Counts the rows of loop `owner` that `rows` marks over all
    /// its runs, or the one row of table top where `owner` is none.
    pub(super) fn marked(&self, owner: Option<u32>, rows: Rows) -> u64 {
        match (rows, owner) {
            (Rows::Never, _) => 0,
            (Rows::Every, None) => 1,
            (Rows::Every, Some(at)) => {
                let looped = &self.loops[at as usize];

                u64::from(looped.runs) * (u64::from(looped.trip) + 1)
            }
            (Rows::Marked(column), _) => {
                let column = &self.columns[column as usize];

                column.shape.ones(&self.store, column.ty.pack(), &self.runs)
            }
        }
    }
}

/// Node of staged table. Most come from terms of the check, and staging
/// adds one per fixed column each loop reads and value it carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Node {
    pub(super) op: Op,
    pub(super) ty: Scalar,
    pub(super) phase: Phase,
    pub(super) span: Span,
    pub(super) seed: Seed,
    pub(super) args: (u32, u32),
}

/// Slots of its table's tape one stream reads in place of
/// element nodes, `base + stride · (k − first)` on each of
/// its `count` iterations from `first`, the `k`-th of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Strided {
    pub(super) first: u32,
    pub(super) base: u32,
    pub(super) stride: i32,
    pub(super) count: u32,
}

/// Static operand of node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Constant {
    /// Static integer, never negative.
    Int(Static),

    /// Word.
    Word(Word),

    /// Field element.
    Field(Field),
}

impl Constant {
    /// Gives the tower coordinates of the constant, a word's bits,
    /// a field element's coordinates and a static integer's magnitude.
    pub(super) fn coordinates(self) -> Limbs {
        match self {
            Self::Int(value) => [value.magnitude(), 0],
            Self::Word(word) => [u128::from(word.bits()), 0],
            Self::Field(field) => field.coordinates(),
        }
    }
}

/// Table, the circuit's or table function's, named by the var that
/// holds it, with the result leaves a table function returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Table {
    pub(super) var: VarId,
    pub(super) protocol: Protocol,
    pub(super) mounted: bool,
    pub(super) nodes: (u32, u32),
    pub(super) loops: (u32, u32),
    pub(super) calls: (u32, u32),
    pub(super) effects: (u32, u32),
    pub(super) results: (u32, u32),
    pub(super) native: Option<u16>,
}

/// Loop over rows. Each of its `runs` takes `trip` rows then
/// one exit row, and each loop in another's body runs on the
/// rows of its `parent` that `rows` marks, one run per row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Loop {
    pub(super) span: Span,
    pub(super) nodes: (u32, u32),
    pub(super) parent: Option<u32>,
    pub(super) rows: Rows,
    pub(super) trip: u32,
    pub(super) runs: u32,
    pub(super) states: (u32, u32),
    pub(super) paths: (u32, u32),
    pub(super) exit: (u32, u32),
}

/// Witness value the loop carries from row to row. Its start is read
/// on the rows of the loop's parent, or once where the loop has none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct State {
    pub(super) node: u32,
    pub(super) start: Arg,
}

/// `recur` of the loop, which passes one value per state of the loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Path {
    pub(super) selector: Rows,
    pub(super) next: (u32, u32),
}

/// Fixed column over the rows of the loop `owner`.
/// Its shape counts rows from the loop's first row,
/// and `reads` marks the rows where terms read it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Column {
    pub(super) ty: Scalar,
    pub(super) owner: u32,

    shape: Shape,
    reads: Rows,
}

impl Column {
    pub(super) fn shape(self) -> Shape {
        self.shape
    }

    pub(super) fn reads(self) -> Rows {
        self.reads
    }
}

/// Call of the table `table` on the rows of loop `owner`,
/// or at table top, whose results are consecutive nodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Call {
    pub(super) table: u32,
    pub(super) args: (u32, u32),
    pub(super) results: (u32, u32),
    pub(super) owner: Option<u32>,
    pub(super) selector: Rows,
    pub(super) span: Span,
}

/// Assertion or publish on the rows of loop `owner`, or at
/// table top, run in program order after the nodes below `at`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Effect {
    pub(super) kind: EffectKind,
    pub(super) args: (u32, u32),
    pub(super) owner: Option<u32>,
    pub(super) selector: Rows,
    pub(super) at: u32,
    pub(super) span: Span,
    pub(super) ty: Option<u32>,
}

/// The rows of its loop each path, call or effect runs on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Rows {
    /// Every row.
    Every,

    /// The rows this fixed column marks.
    Marked(u32),

    /// No row, its guards never holding.
    Never,
}

impl fmt::Display for Rows {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Every => f.write_str(":every"),
            Self::Marked(column) => write!(f, "(marked {column})"),
            Self::Never => f.write_str(":never"),
        }
    }
}

/// Where the terms and loops of the check sit. Each term and loop
/// belongs to the innermost loop of its own table, or to none.
struct Plan {
    table_of: Vec<u32>,
    loop_of: Vec<u32>,
    parents: Vec<Option<u32>>,
    witness: Vec<bool>,
    order: Vec<u32>,
}

impl Plan {
    fn new(checked: &Checked) -> Self {
        let len = checked.graph.len();
        let loops = &checked.loops;

        let mut table_of = vec![0; len];
        for (at, tabled) in checked.tabled.iter().enumerate() {
            table_of[tabled.range.0 as usize..tabled.range.1 as usize].fill(at as u32 + 1);
        }

        let mut order: Vec<u32> = (0..loops.len() as u32).collect();

        order.sort_by_key(|&at| {
            let (start, end) = loops[at as usize].range;

            (start, Reverse(end))
        });

        let mut loop_of = vec![NONE; len];
        let mut parents = vec![None; loops.len()];
        let mut open: Vec<u32> = Vec::new();
        let mut next = 0;

        for id in 0..len {
            while open
                .last()
                .is_some_and(|&top| loops[top as usize].range.1 as usize <= id)
            {
                open.pop();
            }

            let own = |top: &u32| table_of[loops[*top as usize].range.0 as usize] == table_of[id];

            while let Some(&at) = order.get(next)
                && loops[at as usize].range.0 as usize == id
            {
                parents[at as usize] = open.last().copied().filter(own);

                open.push(at);

                next += 1;
            }

            loop_of[id] = open.last().copied().filter(own).unwrap_or(NONE);
        }

        let witness = loops
            .iter()
            .map(|looped| {
                looped
                    .leaves
                    .iter()
                    .any(|leaf| leaf.phase == Phase::Witness)
            })
            .collect();

        Self {
            table_of,
            loop_of,
            parents,
            witness,
            order,
        }
    }

    /// The loop right under `outer` that holds loop `inner`,
    /// the outermost one holding it where `outer` is `NONE`.
    fn child(&self, mut inner: u32, outer: u32) -> u32 {
        while let Some(parent) = self.parents[inner as usize] {
            if parent == outer {
                break;
            }

            inner = parent;
        }

        inner
    }

    /// The loop whose rows each reader in loop `at` runs on, refusing
    /// any loop with no witness state, which has no rows to run on.
    fn rows(&self, checked: &Checked, at: u32) -> Result<u32> {
        match at {
            NONE => Ok(NONE),
            _ if self.witness[at as usize] => Ok(at),
            _ => Err(Error::from(StageFault::SliceWitness).at(checked.loops[at as usize].span)),
        }
    }

    fn holds(&self, outer: u32, mut inner: u32) -> bool {
        loop {
            if inner == outer {
                return true;
            }

            match self.parents[inner as usize] {
                Some(parent) => inner = parent,
                None => return false,
            }
        }
    }

    fn common(&self, a: u32, b: u32) -> u32 {
        if a == NONE || b == NONE {
            return NONE;
        }

        let mut at = a;
        loop {
            if self.holds(at, b) {
                return at;
            }

            match self.parents[at as usize] {
                Some(parent) => at = parent,
                None => return NONE,
            }
        }
    }
}

/// Stages the finished check. The public slice runs every loop at
/// compile time, and the witness computation is copied into one graph.
pub(crate) fn stage(interp: &mut Interpreter, checked: &Checked) -> Result<Staged> {
    let plan = Plan::new(checked);
    let kept = slice::kept(checked, &plan)?;

    let mut wants = slice::wants(checked, &plan, &kept)?;
    let requests = mem::take(&mut wants.requests);
    let mut slice = Slice::new(checked, &plan, requests, &wants.arms)?;

    slice.run(interp)?;

    let (kept, strided) = slice::tapes(checked, &plan, kept, &wants, &slice.requests);

    build::build(checked, &plan, &kept, &strided, &wants, slice)
}
