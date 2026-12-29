// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hekate_core::trace::ColumnType;

use super::codec::{Fault, Files, Reader, choice, record};
use super::field::{Limbs, Tower};
use super::kernel::{Kernel, Operand};
use super::shape::{Pack, Settled, Shape, Store, range};

/// Recipe the filler fills every table of one instance from.
#[derive(Debug)]
pub struct Plan {
    /// Tables in table order, the main one first, empty where a native fills it.
    pub tables: Vec<Table>,

    /// Seat of each table, in the order of `tables`.
    pub seats: Vec<Seat>,

    /// Public slots of the main table, each its virtual column and row.
    pub slots: Vec<(u32, u32)>,
}

impl Plan {
    /// Reads the plan off the `files` of one instance.
    ///
    /// # Errors
    /// File that hkc of this version did not write whole,
    /// or tables other in count than the instance places.
    pub fn read(files: &Files<'_>) -> Result<Self, Fault> {
        let [placed, _] = Reader::open(files.instance)?;
        let Placed { seats, slots } = placed.whole()?;

        if files.tables.len() != seats.len() {
            return Err(Fault::Tables);
        }

        let mut tables = Vec::with_capacity(seats.len());
        for (seat, &file) in seats.iter().zip(files.tables) {
            tables.push(match seat.native {
                Some(_) => Table::default(),
                None => {
                    let [_, plan] = Reader::open(file)?;

                    plan.whole()?
                }
            });
        }

        Ok(Self {
            tables,
            seats,
            slots,
        })
    }
}

/// Seats and public slots of one instance, which its
/// file gives to the filler and to the program alike.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Placed {
    /// Seat of each table in table order, the main one first.
    pub seats: Vec<Seat>,

    /// Public slots of the main table, each its virtual column and row.
    pub slots: Vec<(u32, u32)>,
}

record!(Placed { seats, slots });

/// Plan of one table but for its `Seat`. Its ranges, each start and length,
/// and its indices count in its own arrays, `Gate::Pin` in `Seat::pins`.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Table {
    /// Rows of each of its blocks, one block per call it answers.
    pub block: u32,

    /// Nodes in the order the filler computes them.
    pub nodes: Vec<Node>,

    /// Arguments of nodes, calls, states and paths.
    pub args: Vec<Arg>,

    /// Constants the arguments name.
    pub consts: Vec<Const>,

    /// Values it returns.
    pub results: Vec<Leaf>,

    /// Loops its nodes and calls run in.
    pub loops: Vec<Loop>,

    /// Row of one block each run of each loop starts on.
    pub origins: Vec<u32>,

    /// States of every loop.
    pub states: Vec<State>,

    /// Paths of every loop.
    pub paths: Vec<Path>,

    /// Call sites, each at the index of its entry in `Seat::calls`.
    pub calls: Vec<Call>,

    /// Physical place of its virtual columns, in runs of columns
    /// side by side, each the place of its first one and its count.
    pub places: Vec<(Place, u32)>,

    /// Physical column types, in runs of one type each.
    pub types: Vec<(ColumnType, u32)>,

    /// Fixed columns of the staged graph, by iteration of their loop.
    pub series: Vec<Series>,

    /// Values the shapes of `series` read, field elements flat.
    pub staged: Values,

    /// Rows of one run each loop's clock marks, which `Loop::clock` ranges.
    pub clocks: Vec<u32>,

    /// Slots of the tape each stream of `Op::Tape` reads.
    pub strided: Vec<Strided>,

    /// Rows on which each stream of `Op::Tape` is bound to
    /// the other reader of its slot, which `Strided::binds` ranges.
    pub binds: Vec<Gate>,
}

impl Table {
    /// Tells whether `rows` marks `iteration` of its loop.
    pub fn marks(&self, rows: Rows, iteration: u32) -> bool {
        match rows {
            Rows::Every => true,
            Rows::Marked(series) => self.value(series, iteration) != [0, 0],
            Rows::Never => false,
        }
    }

    /// Reads the value `series` holds on `row`, as the tape
    /// holds it, zero past the `blocks` the table fills.
    pub fn fixed(&self, series: u32, blocks: u32, row: u32) -> Limbs {
        if row >= self.block * blocks {
            return [0, 0];
        }

        let fixed = self.series[series as usize];
        let Some((iteration, _)) = self.position(fixed.owner, row % self.block) else {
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

    /// Finds the iteration of loop `looped` whose rows hold
    /// `row` of one block, and which row of that iteration it is.
    pub fn position(&self, looped: u32, row: u32) -> Option<(u32, u32)> {
        let data = &self.loops[looped as usize];
        let origins = &self.origins[range(data.origins)];

        let run = origins
            .partition_point(|&origin| origin <= row)
            .checked_sub(1)?;

        let past = row - origins[run];
        let step = past.checked_div(data.block)?;

        (step <= data.trip).then_some((run as u32 * (data.trip + 1) + step, past % data.block))
    }

    /// Builds the operand `arg` gives an entry,
    /// the value of each node read through `held`.
    pub fn operand(&self, arg: Arg, held: impl Fn(u32) -> Limbs) -> Operand {
        match arg {
            Arg::Node(at) => {
                let node = &self.nodes[at as usize];

                Operand {
                    value: held(at),
                    width: node.width,
                    field: node.field,
                }
            }
            Arg::Const(at) => {
                let constant = &self.consts[at as usize];

                Operand {
                    value: constant.value,
                    width: constant.width,
                    field: constant.field,
                }
            }
        }
    }

    /// Gives the length of its tape, one past the last
    /// slot its input nodes take or its streams read.
    pub fn inputs(&self) -> usize {
        self.nodes
            .iter()
            .map(|node| {
                let limbs = node.field.map_or(1, Tower::limbs) as usize;
                match node.op {
                    Op::Input(slot) => slot as usize + limbs,
                    Op::Tape(at) => {
                        let tape = self.strided[at as usize];
                        let steps = tape.count.saturating_sub(1) as usize;

                        tape.base as usize + tape.stride.max(0) as usize * steps + limbs
                    }
                    _ => 0,
                }
            })
            .max()
            .unwrap_or(0)
    }

    fn value(&self, series: u32, iteration: u32) -> Limbs {
        let data = self.series[series as usize];
        let Values { store, runs, rows } = &self.staged;

        data.shape.at(data.pack, (store, runs, rows), iteration)
    }
}

record!(Table {
    block,
    nodes,
    args,
    consts,
    results,
    loops,
    origins,
    states,
    paths,
    calls,
    places,
    types,
    series,
    staged,
    clocks,
    strided,
    binds,
});

/// Place of one table in one instance, the part of its
/// plan that the instance settles and `Table` leaves out.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Seat {
    /// Rows of its trace, zero or power of two.
    pub rows: u32,

    /// Blocks it fills, its padding rows after them.
    pub blocks: u32,

    /// Table whose trace `^:mount` appends its columns to,
    /// none where it keeps its own trace.
    pub host: Option<u32>,

    /// Place of its native among those `program` and `witness` take, if it has one.
    pub native: Option<u16>,

    /// Table each call site calls and the block its first call fills there.
    pub calls: Vec<(u32, u32)>,

    /// Fixed virtual columns, by row.
    pub pins: Vec<Pin>,

    /// Values the shapes of `pins` read, field elements in tower coordinates.
    pub pinned: Values,
}

impl Seat {
    /// Reads the value `pin` holds on `row` of the table.
    pub fn pin(&self, pin: u32, row: u32) -> u128 {
        let pin = self.pins[pin as usize];
        let Values { store, runs, rows } = &self.pinned;

        let [value, _] = match pin.shape {
            Settled::Constant(value) => value,
            Settled::Shaped(shape) => shape.at(pin.pack, (store, runs, rows), row),
        };

        value
    }
}

record!(Seat {
    rows,
    blocks,
    host,
    native,
    calls,
    pins,
    pinned
});

/// Node of one table, its op and the columns of its value and cells.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Node {
    /// What its value is on each row.
    pub op: Op,

    /// Its arguments in `Table::args`, the operands alone for entries.
    pub args: (u32, u32),

    /// Bits of its value as operand, the degree for field elements.
    pub width: u16,

    /// Field its value lies in, which the tape
    /// holds flat, none for words and bits.
    pub field: Option<Tower>,

    /// Row of its loop's iteration, or of the block at table top, it runs on.
    pub row: u32,

    /// Loop it runs in, none at table top.
    pub scope: Option<u32>,

    /// Iterations of its loop on which its free value arises.
    pub guard: Rows,

    /// Whether its value takes committed columns.
    pub commits: bool,

    /// Columns its value fills.
    pub values: Columns,

    /// Columns its entry's cells fill.
    pub cells: Cells,

    /// Rows its definition holds on.
    pub define: Gate,

    /// Rows it is carried from onto the next.
    pub copy: Gate,

    /// Rows its checks hold on, its zeroed cells at zero elsewhere.
    pub check: Gate,
}

record!(Node {
    op,
    args,
    width,
    field,
    row,
    scope,
    guard,
    commits,
    values,
    cells,
    define,
    copy,
    check,
});

/// What one node's value is on each row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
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
    /// this entry of `Table::strided` lays the slots out.
    Tape(u32),

    /// Result of this call site.
    Returned(u32),

    /// Committed value this kernel fills.
    Entry(Kernel),

    /// Argument its first argument, which is fixed, picks among the rest.
    Gather,

    /// Its argument, committed.
    Commit,

    /// Zero on every row.
    Zero,
}

choice!(Op {
    0 => Input(slot),
    1 => Fixed(series),
    2 => State(at),
    3 => Hint,
    4 => Stream,
    5 => Tape(at),
    6 => Returned(call),
    7 => Entry(kernel),
    8 => Gather,
    9 => Commit,
    10 => Zero,
});

/// Argument of node, call, state, path or result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arg {
    /// Value this node holds on the row read.
    Node(u32),

    /// This constant.
    Const(u32),
}

choice!(Arg { 0 => Node(at), 1 => Const(at) });

/// Constant, its value as the tape holds it and its bit width as operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Const {
    /// Its bits for a word, its flat bits for a field element.
    pub value: Limbs,

    /// Bits it holds as operand.
    pub width: u16,

    /// Field it lies in, none for words and integers.
    pub field: Option<Tower>,
}

record!(Const {
    value,
    width,
    field
});

/// Value one called table returns, ready on one row of its block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leaf {
    /// Where the value is read.
    pub arg: Arg,

    /// Row of the block it is ready on.
    pub ready: u32,
}

record!(Leaf { arg, ready });

/// Loop of one table, its runs of `trip + 1` iterations of `block` rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Loop {
    /// Iterations of each run before its exit iteration.
    pub trip: u32,

    /// Rows of each iteration.
    pub block: u32,

    /// Its runs' first rows in `Table::origins`, ascending.
    pub origins: (u32, u32),

    /// Its states in `Table::states`.
    pub states: (u32, u32),

    /// Its paths in `Table::paths`.
    pub paths: (u32, u32),

    /// Its clock's rows of one run in `Table::clocks`.
    pub clock: (u32, u32),
}

record!(Loop {
    trip,
    block,
    origins,
    states,
    paths,
    clock
});

/// Value one loop carries from iteration to iteration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State {
    /// Value each run starts it from.
    pub start: Arg,
}

record!(State { start });

/// `recur` of one loop, one next value per state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Path {
    /// Next value of each state, in `Table::args`.
    pub next: (u32, u32),

    /// Rows the path is taken on.
    pub gate: Gate,
}

record!(Path { next, gate });

/// Call site, whose results are consecutive nodes of its table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Call {
    /// Loop it runs in, none at table top.
    pub owner: Option<u32>,

    /// Iterations of its loop it runs on.
    pub selector: Rows,

    /// Whether it spends two rows per call, input then output.
    pub pair: bool,

    /// Its arguments in `Table::args`.
    pub args: (u32, u32),

    /// Its result nodes in `Table::nodes`.
    pub results: (u32, u32),

    /// Row of its iteration it runs on.
    pub row: u32,

    /// Calls it makes per block of its table.
    pub per: u32,

    /// Whether its first result is read on its own row, where the call runs.
    pub early: bool,
}

record!(Call {
    owner,
    selector,
    pair,
    args,
    results,
    row,
    per,
    early
});

/// Iterations of one loop that guard, call or path marks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rows {
    /// Every iteration.
    Every,

    /// Iterations this fixed series holds nonzero on.
    Marked(u32),

    /// No iteration.
    Never,
}

choice!(Rows { 0 => Every, 1 => Marked(series), 2 => Never });

/// Rows of one table that definition, carry, check or path holds on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    /// Every row.
    Always,

    /// No row.
    Never,

    /// Rows on which this pin of `Seat::pins` is nonzero.
    Pin(u32),
}

choice!(Gate { 0 => Always, 1 => Never, 2 => Pin(pin) });

/// Fixed virtual column of one table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pin {
    /// Virtual column it fixes.
    pub column: u32,

    /// How `Seat::pinned` stores its values.
    pub pack: Pack,

    /// Its values by row of the table.
    pub shape: Settled,
}

record!(Pin {
    column,
    pack,
    shape
});

/// Fixed column of the staged graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Series {
    /// Loop whose iterations it counts.
    pub owner: u32,

    /// How `Table::staged` stores its values.
    pub pack: Pack,

    /// Its values by iteration.
    pub shape: Shape,

    /// Whether it rides its loop's clock, which reads its first run
    /// on the rows the clock marks and zero on every other row.
    pub rides: bool,
}

record!(Series {
    owner,
    pack,
    shape,
    rides
});

/// Slots of its table's tape one stream reads, `base + stride · (k − first)`
/// on the `k`-th iteration of each run, `count` iterations from `first` on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Strided {
    /// Iteration of each run that reads the tape first.
    pub first: u32,

    /// Slot iteration `first` reads.
    pub base: u32,

    /// Slots from the read of one iteration to the read of the next.
    pub stride: i32,

    /// Iterations of each run that read the tape.
    pub count: u32,

    /// Rows it is bound on, in `Table::binds`.
    pub binds: (u32, u32),
}

record!(Strided {
    first,
    base,
    stride,
    count,
    binds
});

/// Values one array of shapes reads through each shape's ranges.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Values {
    /// Values each shape's value range names.
    pub store: Store<'static>,

    /// Origin and count of each segment.
    pub runs: Vec<(u32, u32)>,

    /// Rows of each sparse shape.
    pub rows: Vec<u32>,
}

record!(Values { store, runs, rows });

/// Virtual columns of one value, its word and its bits.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Columns {
    /// Column holding it whole, the low half of `gf256` with its high half next.
    pub word: Option<u32>,

    /// First and count of the columns holding its bits, lowest first.
    pub bits: (u32, u32),
}

record!(Columns { word, bits });

/// Virtual columns of one entry's cells.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Cells {
    /// Column of its field element cell, the low
    /// half of `gf256` with its high half next.
    pub field: Option<u32>,

    /// First and count of its bit cells.
    pub bits: (u32, u32),
}

record!(Cells { field, bits });

/// Physical place of one virtual column.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    /// This whole physical column.
    Whole(u32),

    /// This whole physical column, holding field element flat.
    Flat(u32),

    /// This bit of this physical column.
    Bit(u32, u8),
}

impl Place {
    /// Gives the place `count` virtual columns on in the same run.
    pub fn after(self, count: u32) -> Self {
        match self {
            Self::Whole(column) => Self::Whole(column + count),
            Self::Flat(column) => Self::Flat(column + count),
            Self::Bit(column, bit) => Self::Bit(column, bit + count as u8),
        }
    }
}

choice!(Place { 0 => Whole(column), 1 => Flat(column), 2 => Bit(column, bit) });
