// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::borrow::Cow;

use hekate_core::trace::ColumnType;

use super::field::{Limbs, Tower};
use super::kernel::Kernel;
use super::shape::{Pack, Settled, Shape, Store, range};

/// Recipe the filler fills every table of one instance from.
/// Each range in it is start and length into one of its arrays.
#[derive(Debug)]
pub(crate) struct Plan<'p> {
    /// Tables, the main one first and the called ones in build order.
    pub(crate) tables: Cow<'p, [Table]>,

    /// Nodes of every table, each table holding one range of them.
    pub(crate) nodes: Cow<'p, [Node]>,

    /// Arguments of nodes, calls, states and paths.
    pub(crate) args: Cow<'p, [Arg]>,

    /// Constants the arguments name.
    pub(crate) consts: Cow<'p, [Const]>,

    /// Values each called table returns.
    pub(crate) results: Cow<'p, [Leaf]>,

    /// Loops of every table.
    pub(crate) loops: Cow<'p, [Loop]>,

    /// Row of one block each run of each loop starts on.
    pub(crate) origins: Cow<'p, [u32]>,

    /// States of every loop.
    pub(crate) states: Cow<'p, [State]>,

    /// Paths of every loop.
    pub(crate) paths: Cow<'p, [Path]>,

    /// Call sites of every table.
    pub(crate) calls: Cow<'p, [Call]>,

    /// Physical place of each virtual column of every table.
    pub(crate) places: Cow<'p, [Place]>,

    /// Physical column types of every table.
    pub(crate) types: Cow<'p, [ColumnType]>,

    /// Fixed virtual columns of every table, by row.
    pub(crate) pins: Cow<'p, [Pin]>,

    /// Values the shapes of `pins` read, field elements in tower coordinates.
    pub(crate) pinned: Values<'p>,

    /// Fixed columns of the staged graph, by iteration of their loop.
    pub(crate) series: Cow<'p, [Series]>,

    /// Rows of one run each loop's clock marks, which `Loop::clock` ranges.
    pub(crate) clocks: Cow<'p, [u32]>,

    /// Slots of the tape each stream of `Op::Tape` reads.
    pub(crate) strided: Cow<'p, [Strided]>,

    /// Values the shapes of `series` read, field elements flat.
    pub(crate) staged: Values<'p>,

    /// Public slots of the main table, each its virtual column and row.
    pub(crate) slots: Cow<'p, [(u32, u32)]>,
}

impl Plan<'_> {
    /// Tells whether `gate` holds on `row` of its table.
    pub(crate) fn on(&self, gate: Gate, row: u32) -> bool {
        match gate {
            Gate::Always => true,
            Gate::Never => false,
            Gate::Pin(pin) => self.pin(pin, row) != 0,
        }
    }

    /// Reads the value `pin` holds on `row` of its table.
    pub(crate) fn pin(&self, pin: u32, row: u32) -> u128 {
        let pin = self.pins[pin as usize];
        let Values { store, runs, rows } = &self.pinned;

        let [value, _] = match pin.shape {
            Settled::Constant(value) => value,
            Settled::Shaped(shape) => shape.at(pin.pack, (store, runs, rows), row),
        };

        value
    }

    /// Tells whether `rows` marks `iteration` of its loop.
    pub(crate) fn marks(&self, rows: Rows, iteration: u32) -> bool {
        match rows {
            Rows::Every => true,
            Rows::Marked(series) => self.value(series, iteration) != [0, 0],
            Rows::Never => false,
        }
    }

    /// Reads the value `series` holds on `row` of `table`,
    /// as the tape holds it, zero past the table's blocks.
    pub(crate) fn fixed(&self, series: u32, table: usize, row: u32) -> Limbs {
        let data = &self.tables[table];

        if row >= data.block * data.blocks {
            return [0, 0];
        }

        let fixed = self.series[series as usize];
        let Some(iteration) = self.iteration(fixed.owner, row % data.block) else {
            return [0, 0];
        };

        if !fixed.rides {
            return self.value(series, iteration);
        }

        let looped = &self.loops[fixed.owner as usize];
        let offset = iteration % (looped.trip + 1);

        match self.clocks[range(looped.clock)].binary_search(&offset) {
            Ok(_) => self.value(series, offset),
            Err(_) => [0, 0],
        }
    }

    /// Finds the iteration of loop `looped` whose rows hold `row` of one block.
    pub(crate) fn iteration(&self, looped: u32, row: u32) -> Option<u32> {
        let data = &self.loops[looped as usize];
        let origins = &self.origins[range(data.origins)];

        let run = origins
            .partition_point(|&origin| origin <= row)
            .checked_sub(1)?;

        let step = (row - origins[run]).checked_div(data.block)?;

        (step <= data.trip).then_some(run as u32 * (data.trip + 1) + step)
    }

    /// Counts the slots of the tape of `table`, those its input
    /// nodes take and those each of its tape streams reads.
    pub(crate) fn inputs(&self, table: usize) -> usize {
        self.nodes[range(self.tables[table].nodes)]
            .iter()
            .map(|node| {
                let limbs = node.field.map_or(1, Tower::limbs) as usize;
                match node.op {
                    Op::Input(_) => limbs,
                    Op::Tape(at) => self.strided[at as usize].count as usize * limbs,
                    _ => 0,
                }
            })
            .sum()
    }

    /// Gives the row of one block `iteration` of loop `looped` starts on.
    pub(crate) fn start(&self, looped: u32, iteration: u32) -> u32 {
        let data = &self.loops[looped as usize];
        let per = data.trip + 1;

        self.origins[(data.origins.0 + iteration / per) as usize] + (iteration % per) * data.block
    }

    fn value(&self, series: u32, iteration: u32) -> Limbs {
        let data = self.series[series as usize];
        let Values { store, runs, rows } = &self.staged;

        data.shape.at(data.pack, (store, runs, rows), iteration)
    }
}

/// Table of the plan, its rows and its ranges into the plan's arrays.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Table {
    /// Rows of its trace, zero or power of two.
    pub(crate) rows: u32,

    /// Rows of each of its blocks, one block per call it answers.
    pub(crate) block: u32,

    /// Blocks it fills, its padding rows after them.
    pub(crate) blocks: u32,

    /// Its nodes in `Plan::nodes`.
    pub(crate) nodes: (u32, u32),

    /// Its returned values in `Plan::results`.
    pub(crate) results: (u32, u32),

    /// Its call sites in `Plan::calls`.
    pub(crate) calls: (u32, u32),

    /// Its places in `Plan::places`, one per virtual column.
    pub(crate) places: (u32, u32),

    /// Its column types in `Plan::types`, one per physical column.
    pub(crate) types: (u32, u32),

    /// Its pins in `Plan::pins`.
    pub(crate) pins: (u32, u32),

    /// Whether its callers spend two rows per call, input then output.
    pub(crate) pair: bool,

    /// Table whose trace `^:mount` appends its columns to,
    /// none where it keeps its own trace.
    pub(crate) host: Option<u32>,
}

/// Node of one table, its op and the columns of its value and cells.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Node {
    /// What its value is on each row.
    pub(crate) op: Op,

    /// Its arguments in `Plan::args`, the operands alone for entries.
    pub(crate) args: (u32, u32),

    /// Bits of its value as operand, the degree for field elements.
    pub(crate) width: u16,

    /// Field its value lies in, which the tape
    /// holds flat, none for words and bits.
    pub(crate) field: Option<Tower>,

    /// Row of its loop's iteration, or of the block at table top, it runs on.
    pub(crate) row: u32,

    /// Loop it runs in, none at table top.
    pub(crate) scope: Option<u32>,

    /// Iterations of its loop on which its free value arises.
    pub(crate) guard: Rows,

    /// Whether its value takes committed columns.
    pub(crate) commits: bool,

    /// Columns its value fills.
    pub(crate) values: Columns,

    /// Columns its entry's cells fill.
    pub(crate) cells: Cells,

    /// Rows its definition holds on.
    pub(crate) define: Gate,

    /// Rows it is carried from onto the next.
    pub(crate) copy: Gate,

    /// Rows its checks hold on, its zeroed cells at zero elsewhere.
    pub(crate) check: Gate,
}

/// What one node's value is on each row.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Op {
    /// Input at this slot of its table's tape, arising where its guard marks.
    Input(u32),

    /// Value this fixed series holds.
    Fixed(u32),

    /// State at this place among its loop's states.
    State(u32),

    /// Its argument, which the prover supplies.
    Hint,

    /// Argument its iteration picks.
    Stream,

    /// Slot of its table's tape its iteration picks, as
    /// this entry of `Plan::strided` lays the slots out.
    Tape(u32),

    /// Result of this call site.
    Returned(u32),

    /// Committed value this kernel fills.
    Entry(Kernel),

    /// Value this kernel computes for hint alone.
    Computed(Kernel),

    /// Quotient, or remainder where `remainder`, of its two words.
    Divide { remainder: bool },

    /// Argument its first argument picks among the rest.
    Gather,

    /// Its argument, committed.
    Commit,

    /// Zero on every row.
    Zero,
}

/// Argument of node, call, state, path or result.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Arg {
    /// Value this node holds on the row read.
    Node(u32),

    /// This constant.
    Const(u32),
}

/// Constant, its value as the tape holds it and its bit width as operand.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Const {
    /// Its bits for a word, its flat bits for a field element.
    pub(crate) value: Limbs,

    /// Bits it holds as operand.
    pub(crate) width: u16,

    /// Field it lies in, none for words and integers.
    pub(crate) field: Option<Tower>,
}

/// Value one called table returns, ready on one row of its block.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Leaf {
    /// Where the value is read.
    pub(crate) arg: Arg,

    /// Row of the block it is ready on.
    pub(crate) ready: u32,
}

/// Loop of one table, its runs of `trip + 1` iterations of `block` rows.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Loop {
    /// Iterations of each run before its exit iteration.
    pub(crate) trip: u32,

    /// Rows of each iteration.
    pub(crate) block: u32,

    /// Its runs' first rows in `Plan::origins`, ascending.
    pub(crate) origins: (u32, u32),

    /// Its states in `Plan::states`.
    pub(crate) states: (u32, u32),

    /// Its paths in `Plan::paths`.
    pub(crate) paths: (u32, u32),

    /// Its clock's rows of one run in `Plan::clocks`.
    pub(crate) clock: (u32, u32),
}

/// Value one loop carries from iteration to iteration.
#[derive(Clone, Copy, Debug)]
pub(crate) struct State {
    /// Value each run starts it from.
    pub(crate) start: Arg,
}

/// `recur` of one loop, one next value per state.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Path {
    /// Next value of each state in `Plan::args`.
    pub(crate) next: (u32, u32),

    /// Rows the path is taken on.
    pub(crate) gate: Gate,
}

/// Call site, whose results are consecutive nodes of its table.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Call {
    /// Loop it runs in, none at table top.
    pub(crate) owner: Option<u32>,

    /// Iterations of its loop it runs on.
    pub(crate) selector: Rows,

    /// Table it calls.
    pub(crate) table: u32,

    /// Its arguments in `Plan::args`.
    pub(crate) args: (u32, u32),

    /// Its result nodes in `Plan::nodes`.
    pub(crate) results: (u32, u32),

    /// Row of its iteration it runs on.
    pub(crate) row: u32,

    /// Block of the called table its first call fills.
    pub(crate) first: u32,

    /// Calls it makes per block of its table.
    pub(crate) per: u32,

    /// Whether its first result is read on its own row, where the call runs.
    pub(crate) early: bool,
}

/// Iterations of one loop that guard, call or path marks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Rows {
    /// Every iteration.
    Every,

    /// Iterations this fixed series holds nonzero on.
    Marked(u32),

    /// No iteration.
    Never,
}

/// Rows of one table that definition, carry, check or path holds on.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Gate {
    /// Every row.
    Always,

    /// No row.
    Never,

    /// Rows this pin holds nonzero on.
    Pin(u32),
}

/// Fixed virtual column of one table.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Pin {
    /// Virtual column it fixes.
    pub(crate) column: u32,

    /// How `Plan::pinned` stores its values.
    pub(crate) pack: Pack,

    /// Its values by row of the table.
    pub(crate) shape: Settled,
}

/// Fixed column of the staged graph.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Series {
    /// Loop whose iterations it counts.
    pub(crate) owner: u32,

    /// How `Plan::staged` stores its values.
    pub(crate) pack: Pack,

    /// Its values by iteration.
    pub(crate) shape: Shape,

    /// Whether it rides its loop's clock, which reads its first run
    /// on the rows the clock marks and zero on every other row.
    pub(crate) rides: bool,
}

/// Slots of its table's tape one stream reads, `base + stride · (k − first)`
/// on the `k`-th iteration of each run, `count` iterations from `first` on.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Strided {
    /// Iteration of each run that reads the tape first.
    pub(crate) first: u32,

    /// Slot iteration `first` reads.
    pub(crate) base: u32,

    /// Slots from the read of one iteration to the read of the next.
    pub(crate) stride: i32,

    /// Iterations of each run that read the tape.
    pub(crate) count: u32,
}

/// Values one array of shapes reads through each shape's ranges.
#[derive(Debug)]
pub(crate) struct Values<'p> {
    /// Values each shape's value range names.
    pub(crate) store: Store<'p>,

    /// Origin and count of each segment.
    pub(crate) runs: Cow<'p, [(u32, u32)]>,

    /// Rows of each sparse shape.
    pub(crate) rows: Cow<'p, [u32]>,
}

/// Virtual columns of one value, its word and its bits.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Columns {
    /// Column holding it whole, the low half of `gf256` with its high half next.
    pub(crate) word: Option<u32>,

    /// First and count of the columns holding its bits, lowest first.
    pub(crate) bits: (u32, u32),
}

/// Virtual columns of one entry's cells.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Cells {
    /// Column of its field element cell, the low
    /// half of `gf256` with its high half next.
    pub(crate) field: Option<u32>,

    /// First and count of its bit cells.
    pub(crate) bits: (u32, u32),
}

/// Physical place of one virtual column.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Place {
    /// This whole physical column.
    Whole(u32),

    /// This whole physical column, holding field element flat.
    Flat(u32),

    /// This bit of this physical column.
    Bit(u32, u8),
}
