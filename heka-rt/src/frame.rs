// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::mem;

use hekate_core::trace::TraceColumn;
use hekate_math::{Bit, Flat};
use zeroize::Zeroizing;

use super::field::{self, Limbs, Raw, Tower};
use super::fill::Error;
use super::kernel::{Cell, Kernel};
use super::plan::{Arg, Columns, Gate, Node, Op, Pin, Place, Plan, Values};
use super::shape::{Settled, range};

/// Cell of one column type, as the trace holds it.
trait Stored {
    /// Builds the cell from `bits`, kept as they are where the column
    /// holds its elements flat and read as tower coordinates elsewhere.
    fn of(bits: u128, flat: bool) -> Self;

    /// Gives the cell's bits, those of a field element in tower coordinates.
    fn tower(self) -> u128;
}

impl Stored for Bit {
    fn of(bits: u128, _: bool) -> Self {
        Self::new(bits as u8)
    }

    fn tower(self) -> u128 {
        u128::from(self.get())
    }
}

impl<F: Raw> Stored for Flat<F> {
    fn of(bits: u128, flat: bool) -> Self {
        let block = F::of([bits, 0]);
        match flat {
            true => Self::from_raw(block),
            false => block.to_hardware(),
        }
    }

    fn tower(self) -> u128 {
        self.to_tower().raw()[0]
    }
}

/// Source that holds the value as the tape does.
const HELD: u16 = 0;

/// Source that holds the value's tower coordinates.
const TOWERED: u16 = 1;

macro_rules! each_width {
    ($column:expr, $cells:ident => $body:expr) => {
        match $column {
            TraceColumn::Bit($cells) => $body,
            TraceColumn::B8($cells) => $body,
            TraceColumn::B16($cells) => $body,
            TraceColumn::B32($cells) => $body,
            TraceColumn::B64($cells) => $body,
            TraceColumn::B128($cells) => $body,
        }
    };
}

/// Run of bits that one OR moves from one
/// limb of a value into one cell of a row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Segment {
    /// Physical column of the cell.
    column: u32,

    /// Value the run is read from, by its place among those the write takes.
    source: u16,

    limb: u8,

    /// First bit of the run in its limb.
    shift: u8,

    /// Bits of the run, 128 for a whole limb.
    count: u8,

    /// First bit of the cell the run takes.
    at: u8,
}

impl Segment {
    /// Places one whole limb at `place`, its
    /// lowest bit alone where the place is one bit.
    fn whole(place: Place, source: u16, limb: u32) -> Self {
        let (count, at) = match place {
            Place::Whole(_) | Place::Flat(_) => (128, 0),
            Place::Bit(_, at) => (1, at),
        };

        Self {
            column: column_of(place),
            source,
            limb: limb as u8,
            shift: 0,
            count,
            at,
        }
    }

    fn bit(place: Place, source: u16, bit: u32) -> Self {
        let at = match place {
            Place::Whole(_) | Place::Flat(_) => 0,
            Place::Bit(_, at) => at,
        };

        Self {
            column: column_of(place),
            source,
            limb: (bit / 128) as u8,
            shift: (bit % 128) as u8,
            count: 1,
            at,
        }
    }

    /// Tells whether `next` carries this run on,
    /// bit after bit in its limb and in its cell.
    fn joins(self, next: Self) -> bool {
        self.beside(next)
            && self.shift + self.count == next.shift
            && self.at + self.count == next.at
    }

    /// Tells whether this run places every bit of
    /// `other` in the same cell at the same bits.
    fn covers(self, other: Self) -> bool {
        self.beside(other)
            && self.shift <= other.shift
            && other.shift + other.count <= self.shift + self.count
            && other.shift - self.shift == other.at.wrapping_sub(self.at)
    }

    fn beside(self, other: Self) -> bool {
        (self.column, self.source, self.limb) == (other.column, other.source, other.limb)
    }
}

/// Segments by which one node's value and its entry's cells reach their row.
#[derive(Clone, Copy, Debug)]
struct Write {
    value: (u32, u32),

    /// Field whose tower coordinates the value's segments read beside the value.
    towered: Option<Tower>,

    cells: (u32, u32),
    groups: u32,

    /// Whether the entry gives zeros alone, cells and result, for nodes at zero.
    keeps_zero: bool,
}

/// Cells of one row on their way to the trace, and the columns it has written.
pub(crate) struct Scratch {
    cells: Zeroizing<Vec<u128>>,
    written: Vec<u32>,
    marked: Vec<bool>,
}

impl Scratch {
    pub(crate) fn new(columns: usize) -> Self {
        Self {
            cells: Zeroizing::new(vec![0; columns]),
            written: Vec::with_capacity(columns),
            marked: vec![false; columns],
        }
    }

    fn put(&mut self, column: u32, bits: u128) {
        let at = column as usize;

        self.cells[at] |= bits;

        if !self.marked[at] {
            self.marked[at] = true;
            self.written.push(column);
        }
    }
}

/// Gates and loop positions of one row, which the plan
/// alone decides, read once for every node of its table.
pub(crate) struct Control {
    pub(crate) row: Option<u32>,
    pins: u32,
    gates: Vec<bool>,
    loops: u32,
    positions: Vec<Option<(u32, u32)>>,
}

impl Control {
    pub(crate) fn new(frame: &Frame) -> Self {
        Self {
            row: None,
            pins: frame.pins.0,
            gates: vec![false; frame.pins.1 as usize],
            loops: frame.loops.0,
            positions: vec![None; frame.loops.1 as usize],
        }
    }

    /// Reads from `plan` the gates of `row` and, where the row lies
    /// on row `offset` of a block, its position in each loop.
    pub(crate) fn read(
        &mut self,
        plan: &Plan<'_>,
        frame: &Frame,
        row: Option<u32>,
        offset: Option<u32>,
    ) {
        self.row = row;

        for &pin in &frame.gates {
            self.gates[(pin - self.pins) as usize] = row.is_some_and(|row| plan.pin(pin, row) != 0);
        }

        for (position, looped) in self.positions.iter_mut().zip(self.loops..) {
            *position = offset.and_then(|offset| plan.position(looped, offset));
        }
    }

    /// Tells whether `gate` holds on the row, which none does before row 0.
    pub(crate) fn on(&self, gate: Gate) -> bool {
        match gate {
            Gate::Always => self.row.is_some(),
            Gate::Never => false,
            Gate::Pin(pin) => self.gates[(pin - self.pins) as usize],
        }
    }

    /// Gives the iteration of loop `looped` the row
    /// lies in and which row of that iteration it is.
    pub(crate) fn position(&self, looped: u32) -> Option<(u32, u32)> {
        self.positions[(looped - self.loops) as usize]
    }
}

/// Layout of one table's fill that the plan fixes before the first
/// row, which is the cells each value reaches, the columns
/// fixed values own and the row its padding repeats from.
pub(crate) struct Frame {
    segments: Vec<Segment>,
    writes: Vec<Write>,
    flat: Vec<bool>,

    /// Physical columns nodes write.
    walked: Vec<u32>,

    /// Place and pin of each fixed value that shares a cell with a node's value.
    rowed: Vec<(Place, u32)>,

    /// Place and pin of each fixed value in a column no node writes, by column.
    fixed: Vec<(Place, u32)>,

    pins: (u32, u32),

    /// Pins the table reads as gates.
    gates: Vec<u32>,

    /// First loop its nodes and calls run in, and the count of loops from it on.
    loops: (u32, u32),

    /// Last row the walk fills, every row past it holding the same cells.
    pub(crate) settled: u32,
}

impl Frame {
    /// Works out the frame of `table` from
    /// `plan`, which is public, and from no input.
    pub(crate) fn new(plan: &Plan<'_>, table: usize) -> Self {
        let data = &plan.tables[table];
        let nodes = &plan.nodes[range(data.nodes)];
        let places = &plan.places[range(data.places)];
        let columns = data.types.1 as usize;

        let mut segments = Vec::new();
        let mut writes = Vec::with_capacity(nodes.len());

        for node in nodes {
            let first = segments.len() as u32;
            let towered = match node.commits {
                true => valued(&mut segments, places, node),
                false => None,
            };

            let middle = segments.len() as u32;

            let (groups, keeps_zero) = match node.op {
                Op::Entry(kernel) => {
                    celled(&mut segments, places, node, kernel);

                    let groups = kernel.cells().count();

                    (groups, keeps_zero(plan, node, kernel, groups))
                }
                _ => (0, false),
            };

            writes.push(Write {
                value: (first, middle - first),
                towered,
                cells: (middle, segments.len() as u32 - middle),
                groups: groups as u32,
                keeps_zero,
            });
        }

        let mut flat = vec![false; columns];
        for &place in places {
            if let Place::Flat(column) = place {
                flat[column as usize] = true;
            }
        }

        let mut written = vec![false; columns];
        for segment in &segments {
            written[segment.column as usize] = true;
        }

        let (rowed, mut fixed): (Vec<_>, Vec<_>) = range(data.pins)
            .map(|pin| (places[plan.pins[pin].column as usize], pin as u32))
            .partition(|&(place, _)| written[column_of(place) as usize]);

        fixed.sort_by_key(|&(place, _)| column_of(place));

        let walked = (0..columns as u32)
            .filter(|&column| written[column as usize])
            .collect();

        let owners = nodes.iter().filter_map(|node| node.scope);
        let owners = owners.chain(
            plan.calls[range(data.calls)]
                .iter()
                .filter_map(|call| call.owner),
        );

        let loops = match (owners.clone().min(), owners.max()) {
            (Some(first), Some(last)) => (first, last - first + 1),
            _ => (0, 0),
        };

        let gates = gates_of(plan, nodes);
        let lodged = rowed.iter().map(|&(_, pin)| pin);
        let settled = settled(plan, table, gates.iter().copied().chain(lodged));

        Self {
            segments,
            writes,
            flat,
            walked,
            rowed,
            fixed,
            pins: data.pins,
            gates,
            loops,
            settled,
        }
    }

    pub(crate) fn groups(&self, node: usize) -> usize {
        self.writes[node].groups as usize
    }

    /// Tells whether the entry of local node `node` gives
    /// zeros alone where every node it reads is held at zero.
    pub(crate) fn keeps_zero(&self, node: usize) -> bool {
        self.writes[node].keeps_zero
    }

    /// ORs the value of local node `node` into the cells of `row` it commits to.
    pub(crate) fn write(&self, node: usize, row: &mut Scratch, value: Limbs) {
        let write = self.writes[node];
        let coordinates = match write.towered {
            Some(tower) => field::coordinates(tower, value),
            None => value,
        };

        self.put(write.value, row, &[value, coordinates]);
    }

    /// ORs the cells the entry of local node `node` filled into `row`.
    pub(crate) fn cells(&self, node: usize, row: &mut Scratch, cells: &[Limbs]) {
        self.put(self.writes[node].cells, row, cells);
    }

    /// ORs into `row` the fixed values of row
    /// `at` that share a cell with a node's value.
    pub(crate) fn pins(&self, plan: &Plan<'_>, row: &mut Scratch, at: u32) {
        for &(place, pin) in &self.rowed {
            row.put(column_of(place), cell_bits(place, plan.pin(pin, at)));
        }
    }

    /// Stores the cells written in `row` as
    /// row `at` of `columns` and clears them.
    ///
    /// # Errors
    /// `Error::Trace` where `at` lies past the columns.
    pub(crate) fn flush(
        &self,
        columns: &mut [TraceColumn],
        row: &mut Scratch,
        at: usize,
    ) -> Result<(), Error> {
        for column in row.written.drain(..) {
            let column = column as usize;
            let bits = mem::take(&mut row.cells[column]);
            let flat = self.flat[column];

            row.marked[column] = false;

            each_width!(&mut columns[column], cells => {
                *cells.get_mut(at).ok_or(Error::Trace)? = Stored::of(bits, flat);
            });
        }

        Ok(())
    }

    /// Fills each column no node writes from the shapes of its pins, run by run.
    pub(crate) fn fix(&self, plan: &Plan<'_>, columns: &mut [TraceColumn]) {
        let height = columns.first().map_or(0, TraceColumn::len);
        let Values { store, runs, rows } = &plan.pinned;

        let mut held = vec![0u128; height];
        for group in self
            .fixed
            .chunk_by(|one, other| column_of(one.0) == column_of(other.0))
        {
            for &(place, pin) in group {
                let Pin { pack, shape, .. } = plan.pins[pin as usize];

                let mut lodge = |start: u32, count: u32, value: Limbs| {
                    for cell in &mut held[range((start, count))] {
                        *cell |= cell_bits(place, value[0]);
                    }
                };

                match shape {
                    Settled::Constant(value) => lodge(0, height as u32, value),
                    Settled::Shaped(shape) => {
                        shape.walk(pack, (store, runs, rows), height as u32, lodge);
                    }
                }
            }

            let column = column_of(group[0].0) as usize;
            let flat = self.flat[column];

            each_width!(&mut columns[column], cells => {
                for (cell, bits) in cells.iter_mut().zip(&mut held) {
                    *cell = Stored::of(mem::take(bits), flat);
                }
            });
        }
    }

    /// Copies the cells nodes wrote on row `from` onto every row past it.
    pub(crate) fn repeat(&self, columns: &mut [TraceColumn], from: usize) {
        for &column in &self.walked {
            each_width!(&mut columns[column as usize], cells => {
                let (head, tail) = cells.split_at_mut(from + 1);

                tail.fill(head[from]);
            });
        }
    }

    fn put(&self, segments: (u32, u32), row: &mut Scratch, values: &[Limbs]) {
        for segment in &self.segments[range(segments)] {
            let limb = values[usize::from(segment.source)][usize::from(segment.limb)];
            let run = (limb >> segment.shift) & (u128::MAX >> (128 - segment.count));

            row.put(segment.column, run << segment.at);
        }
    }
}

/// Reads what `columns` hold at `place` on `row`, a field
/// element in tower coordinates, none where `row` lies past them.
pub(crate) fn read(columns: &[TraceColumn], place: Place, row: usize) -> Option<u128> {
    let cell = each_width!(&columns[column_of(place) as usize], cells => {
        cells.get(row)?.tower()
    });

    match place {
        Place::Whole(_) | Place::Flat(_) => Some(cell),
        Place::Bit(_, bit) => Some((cell >> bit) & 1),
    }
}

/// Appends the segments of `node`'s committed value, as `places` lays its
/// columns out, and gives the field whose tower coordinates they read.
fn valued(segments: &mut Vec<Segment>, places: &[Place], node: &Node) -> Option<Tower> {
    let Columns {
        word,
        bits: (first, count),
    } = node.values;

    let towered = match word.map(|word| places[word as usize]) {
        None | Some(Place::Flat(_)) if count == 0 => None,
        _ => node.field,
    };

    let read = match towered {
        Some(_) => TOWERED,
        None => HELD,
    };

    let from = segments.len();

    if let Some(word) = word {
        for limb in 0..node.field.map_or(1, Tower::limbs) {
            let place = places[(word + limb) as usize];
            let source = match place {
                Place::Flat(_) => HELD,
                Place::Whole(_) | Place::Bit(..) => read,
            };

            segments.push(Segment::whole(place, source, limb));
        }
    }

    for bit in 0..count {
        segments.push(Segment::bit(places[(first + bit) as usize], read, bit));
    }

    join(segments, from);
    dedupe(segments, from);

    towered
}

/// Appends the segments of the cells `kernel` fills for `node`,
/// group by group in the order the filler holds their values.
fn celled(segments: &mut Vec<Segment>, places: &[Place], node: &Node, kernel: Kernel) {
    let cells = node.cells;
    let from = segments.len();

    let mut next = cells.bits.0;
    for (group, cell) in kernel.cells().enumerate() {
        match (cell, cells.field) {
            (Cell::Bits(count), _) if cells.bits.1 > 0 => {
                for bit in 0..u32::from(count) {
                    segments.push(Segment::bit(places[next as usize], group as u16, bit));

                    next += 1;
                }
            }
            (Cell::Field(tower), Some(field)) => {
                for limb in 0..tower.limbs() {
                    let place = places[(field + limb) as usize];
                    segments.push(Segment::whole(place, group as u16, limb));
                }
            }
            _ => {}
        }
    }

    join(segments, from);
}

fn join(segments: &mut Vec<Segment>, from: usize) {
    let mut kept = from;
    for at in from..segments.len() {
        let next = segments[at];
        match kept > from && segments[kept - 1].joins(next) {
            true => segments[kept - 1].count += next.count,
            false => {
                segments[kept] = next;
                kept += 1;
            }
        }
    }

    segments.truncate(kept);
}

/// Drops each segment from `from` on whose bits another of them already
/// places in the same cell, where one more OR of them adds nothing.
fn dedupe(segments: &mut Vec<Segment>, from: usize) {
    let mut kept = from;
    for at in from..segments.len() {
        let own = segments[at];
        let covered = segments[from..kept].iter().any(|held| held.covers(own))
            || segments[at + 1..]
                .iter()
                .any(|later| later.covers(own) && !own.covers(*later));

        if !covered {
            segments[kept] = own;
            kept += 1;
        }
    }

    segments.truncate(kept);
}

/// Tells whether `kernel` gives zeros alone, cells and
/// result, where each node that `node` reads holds zero.
fn keeps_zero(plan: &Plan<'_>, node: &Node, kernel: Kernel, groups: usize) -> bool {
    let operands: Vec<_> = plan.args[range(node.args)]
        .iter()
        .map(|&arg| plan.operand(arg, |_| [0, 0]))
        .collect();

    let mut cells = vec![[0, 0]; groups];
    let result = kernel.fill(&operands, &mut cells);

    result == Some([0, 0]) && cells.iter().all(|&cell| cell == [0, 0])
}

/// Collects the pins `nodes` read as gates,
/// those of loop paths and tape binds among them.
fn gates_of(plan: &Plan<'_>, nodes: &[Node]) -> Vec<u32> {
    let mut gates = Vec::new();
    for node in nodes {
        gates.extend([node.define, node.copy, node.check]);

        match (node.op, node.scope) {
            (Op::State(_), Some(scope)) => {
                let paths = &plan.paths[range(plan.loops[scope as usize].paths)];

                gates.extend(paths.iter().map(|path| path.gate));
            }
            (Op::Tape(tape), _) => {
                gates.extend_from_slice(&plan.binds[range(plan.strided[tape as usize].binds)]);
            }
            _ => {}
        }
    }

    let mut pins: Vec<_> = gates
        .into_iter()
        .filter_map(|gate| match gate {
            Gate::Pin(pin) => Some(pin),
            Gate::Always | Gate::Never => None,
        })
        .collect();

    pins.sort_unstable();
    pins.dedup();

    pins
}

/// Finds the last row of `table` the walk must fill. Once its `pins` settle,
/// one map takes each padding row to the next and gives the same row
/// applied twice, unless a loop path stays on or a node reads a later node.
fn settled(plan: &Plan<'_>, table: usize, pins: impl Iterator<Item = u32>) -> u32 {
    let data = &plan.tables[table];
    let last = data.rows.saturating_sub(1);

    for (own, node) in range(data.nodes).zip(&plan.nodes[range(data.nodes)]) {
        let later = plan.args[range(node.args)]
            .iter()
            .any(|&arg| matches!(arg, Arg::Node(read) if read as usize >= own));

        let looping = match (node.op, node.scope) {
            (Op::State(_), Some(scope)) => plan.paths[range(plan.loops[scope as usize].paths)]
                .iter()
                .any(|path| stays(plan, path.gate)),
            _ => false,
        };

        if later || looping {
            return last;
        }
    }

    pins.map(|pin| ends(plan, pin))
        .max()
        .unwrap_or(0)
        .saturating_add(1)
        .max(data.block * data.blocks)
        .min(last)
}

/// Gives the row from which on `pin` holds one value.
fn ends(plan: &Plan<'_>, pin: u32) -> u32 {
    match plan.pins[pin as usize].shape {
        Settled::Constant(_) => 0,
        Settled::Shaped(shape) => shape.end(&plan.pinned.runs, &plan.pinned.rows),
    }
}

/// Tells whether `gate` holds on every row past the one `ends` gives.
fn stays(plan: &Plan<'_>, gate: Gate) -> bool {
    match gate {
        Gate::Always => true,
        Gate::Never => false,
        Gate::Pin(pin) => match plan.pins[pin as usize].shape {
            Settled::Constant([value, _]) => value != 0,
            Settled::Shaped(_) => false,
        },
    }
}

fn cell_bits(place: Place, value: u128) -> u128 {
    match place {
        Place::Whole(_) | Place::Flat(_) => value,
        Place::Bit(_, bit) => (value & 1) << bit,
    }
}

fn column_of(place: Place) -> u32 {
    match place {
        Place::Whole(column) | Place::Flat(column) | Place::Bit(column, _) => column,
    }
}

#[cfg(test)]
mod tests {
    use std::borrow::Cow;

    use hekate_core::trace::{ColumnType, TraceBuilder, get_col_views};
    use hekate_math::Block128;

    use super::super::fill::fill;
    use super::super::kernel::{self, Lowering};
    use super::super::plan::{Cells, Const, Loop, Path, Rows, Table};
    use super::super::shape::{Pack, Shape, Store};
    use super::*;

    const COLUMNS: u32 = 4;

    const FIELDS: [Option<Tower>; 7] = [
        None,
        Some(Tower::B8),
        Some(Tower::B16),
        Some(Tower::B32),
        Some(Tower::B64),
        Some(Tower::B128),
        Some(Tower::B256),
    ];

    const WIDTHS: [(ColumnType, Tower); 5] = [
        (ColumnType::B8, Tower::B8),
        (ColumnType::B16, Tower::B16),
        (ColumnType::B32, Tower::B32),
        (ColumnType::B64, Tower::B64),
        (ColumnType::B128, Tower::B128),
    ];

    struct Splitmix64(u64);

    impl Splitmix64 {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);

            let mixed = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            let mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);

            mixed ^ (mixed >> 31)
        }

        fn below(&mut self, bound: u32) -> u32 {
            (self.next() % u64::from(bound)) as u32
        }

        fn limbs(&mut self) -> Limbs {
            [(); 2].map(|()| (u128::from(self.next()) << 64) | u128::from(self.next()))
        }

        fn word(&mut self) -> Vec<Place> {
            let kind = self.below(3);

            (0..2)
                .map(|_| {
                    let column = self.below(COLUMNS);
                    match kind {
                        0 => Place::Whole(column),
                        1 => Place::Flat(column),
                        _ => Place::Bit(column, self.below(128) as u8),
                    }
                })
                .collect()
        }

        fn runs(&mut self, count: u32) -> Vec<Place> {
            let mut places = Vec::new();
            while places.len() < count as usize {
                let column = self.below(COLUMNS);
                let first = self.below(2) * self.below(128);
                let last = first + self.below(128 - first);

                places.extend((first..=last).map(|at| Place::Bit(column, at as u8)));
            }

            places.truncate(count as usize);

            places
        }
    }

    fn node(op: Op, commits: bool) -> Node {
        Node {
            op,
            args: (0, 0),
            width: 1,
            field: None,
            row: 0,
            scope: None,
            guard: Rows::Every,
            commits,
            values: Columns::default(),
            cells: Cells::default(),
            define: Gate::Always,
            copy: Gate::Never,
            check: Gate::Always,
        }
    }

    fn unpinned() -> Values<'static> {
        Values {
            store: Store::default(),
            runs: Cow::Borrowed(&[]),
            rows: Cow::Borrowed(&[]),
        }
    }

    fn planned(
        (rows, used): (u32, u32),
        nodes: Vec<Node>,
        places: Vec<Place>,
        types: Vec<ColumnType>,
        pins: Vec<Pin>,
    ) -> Plan<'static> {
        let table = Table {
            rows,
            block: used,
            blocks: 1,
            nodes: (0, nodes.len() as u32),
            results: (0, 0),
            calls: (0, 0),
            places: (0, places.len() as u32),
            types: (0, types.len() as u32),
            pins: (0, pins.len() as u32),
            pair: false,
            host: None,
            native: None,
        };

        Plan {
            tables: Cow::Owned(vec![table]),
            nodes: Cow::Owned(nodes),
            args: Cow::Borrowed(&[]),
            consts: Cow::Borrowed(&[]),
            results: Cow::Borrowed(&[]),
            loops: Cow::Borrowed(&[]),
            origins: Cow::Borrowed(&[]),
            states: Cow::Borrowed(&[]),
            paths: Cow::Borrowed(&[]),
            calls: Cow::Borrowed(&[]),
            places: Cow::Owned(places),
            types: Cow::Owned(types),
            pins: Cow::Owned(pins),
            pinned: unpinned(),
            series: Cow::Borrowed(&[]),
            clocks: Cow::Borrowed(&[]),
            strided: Cow::Borrowed(&[]),
            binds: Cow::Borrowed(&[]),
            staged: unpinned(),
            slots: Cow::Borrowed(&[]),
        }
    }

    fn placed(row: &mut [u128], place: Place, value: u128) {
        row[column_of(place) as usize] |= cell_bits(place, value);
    }

    fn valued_singly(places: &[Place], node: &Node, value: Limbs) -> Vec<u128> {
        let coordinates = node
            .field
            .map_or(value, |tower| field::coordinates(tower, value));

        let mut row = vec![0; COLUMNS as usize];

        if let Some(word) = node.values.word {
            for limb in 0..node.field.map_or(1, Tower::limbs) {
                let place = places[(word + limb) as usize];
                let held = match place {
                    Place::Flat(_) => value,
                    Place::Whole(_) | Place::Bit(..) => coordinates,
                };

                placed(&mut row, place, held[limb as usize]);
            }
        }

        for (bit, &place) in (0..).zip(&places[range(node.values.bits)]) {
            placed(&mut row, place, field::bits(coordinates, bit, 1));
        }

        row
    }

    fn celled_singly(places: &[Place], node: &Node, kernel: Kernel, cells: &[Limbs]) -> Vec<u128> {
        let mut row = vec![0; COLUMNS as usize];
        let mut bits = places[range(node.cells.bits)].iter();

        for (group, &value) in kernel.cells().zip(cells) {
            match (group, node.cells.field) {
                (Cell::Bits(count), _) => {
                    for (bit, &place) in (0..u32::from(count)).zip(&mut bits) {
                        placed(&mut row, place, field::bits(value, bit, 1));
                    }
                }
                (Cell::Field(tower), Some(field)) => {
                    for limb in 0..tower.limbs() {
                        let place = places[(field + limb) as usize];

                        placed(&mut row, place, value[limb as usize]);
                    }
                }
                (Cell::Field(_), None) => {}
            }
        }

        row
    }

    #[test]
    fn segments_place_what_single_bits_place() {
        let mut random = Splitmix64(1);

        for _ in 0..500 {
            let field = FIELDS[random.below(7) as usize];
            let count = random.below(field.map_or(128, Tower::bits) + 1);

            let mut places = random.word();

            places.extend(random.runs(count));

            let kept = Node {
                field,
                values: Columns {
                    word: (random.below(4) > 0).then_some(0),
                    bits: (2, count),
                },
                ..node(Op::Commit, true)
            };

            let types = vec![ColumnType::B128; COLUMNS as usize];
            let plan = planned((4, 4), vec![kept], places.clone(), types, Vec::new());
            let frame = Frame::new(&plan, 0);

            for _ in 0..24 {
                let value = random.limbs();
                let mut row = Scratch::new(COLUMNS as usize);

                frame.write(0, &mut row, value);

                assert_eq!(
                    *row.cells,
                    valued_singly(&places, &kept, value),
                    "{places:?}"
                );
            }
        }
    }

    #[test]
    fn entry_cells_land_where_single_bits_do() {
        let mut random = Splitmix64(2);

        for (lowering, width) in [
            (Lowering::Add { checked: true }, 32),
            (Lowering::Mul { checked: true }, 64),
            (Lowering::Mul { checked: false }, 16),
            (Lowering::Equal, 64),
            (Lowering::Inverse, 256),
            (Lowering::Quotient { remainder: true }, 8),
        ] {
            let kernel = Kernel { lowering, width };
            let count: u32 = kernel
                .cells()
                .map(|cell| match cell {
                    Cell::Bits(count) => u32::from(count),
                    Cell::Field(_) => 0,
                })
                .sum();

            for field in [None, Some(0)] {
                let mut places = random.word();

                places.extend(random.runs(count));

                let entry = Node {
                    args: (0, 2),
                    cells: Cells {
                        field,
                        bits: (2, count),
                    },
                    ..node(Op::Entry(kernel), false)
                };

                let nodes = vec![node(Op::Commit, false), entry];
                let types = vec![ColumnType::B128; COLUMNS as usize];
                let mut plan = planned((4, 4), nodes, places.clone(), types, Vec::new());

                plan.args = Cow::Borrowed(&[Arg::Node(0), Arg::Node(0)]);

                let frame = Frame::new(&plan, 0);

                for _ in 0..24 {
                    let cells: Vec<_> = kernel.cells().map(|_| random.limbs()).collect();
                    let mut row = Scratch::new(COLUMNS as usize);

                    frame.cells(1, &mut row, &cells);

                    assert_eq!(
                        *row.cells,
                        celled_singly(&places, &entry, kernel, &cells),
                        "{kernel:?} {places:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn word_beside_its_own_bits_takes_one_segment() {
        let mut places = vec![Place::Whole(1)];

        places.extend((0..64).map(|bit| Place::Bit(1, bit)));

        let kept = Node {
            values: Columns {
                word: Some(0),
                bits: (1, 64),
            },
            ..node(Op::Commit, true)
        };

        let types = vec![ColumnType::B64; 2];
        let plan = planned((4, 4), vec![kept], places, types, Vec::new());

        assert_eq!(
            Frame::new(&plan, 0).segments,
            [Segment::whole(Place::Whole(1), HELD, 0)]
        );
    }

    #[test]
    fn flushed_cells_hold_bits_in_basis_of_their_column() {
        let mut random = Splitmix64(3);

        for (ty, tower) in WIDTHS {
            for place in [Place::Whole(0), Place::Flat(0)] {
                let kept = Node {
                    values: Columns {
                        word: Some(0),
                        bits: (0, 0),
                    },
                    ..node(Op::Commit, true)
                };

                let plan = planned((4, 4), vec![kept], vec![place], vec![ty], Vec::new());
                let frame = Frame::new(&plan, 0);
                let mut trace = TraceBuilder::new_secret(&[ty], 2).unwrap().build();
                let mut row = Scratch::new(1);

                for at in 0..4 {
                    let [bits, _] = random.limbs();

                    frame.write(0, &mut row, [bits, 0]);
                    frame.flush(&mut trace.columns, &mut row, at).unwrap();

                    let flat = match place {
                        Place::Flat(_) => [bits, 0],
                        Place::Whole(_) | Place::Bit(..) => field::flat(tower, [bits, 0]),
                    };

                    let (bytes, width) = get_col_views(&trace.columns)[0];

                    assert_eq!((&row.cells[..], &row.marked[..]), (&[0][..], &[false][..]));
                    assert_eq!(
                        bytes[at * width..][..width],
                        flat[0].to_le_bytes()[..width],
                        "{ty:?} {place:?}"
                    );
                    assert_eq!(
                        read(&trace.columns, place, at),
                        Some(field::coordinates(tower, flat)[0]),
                        "{ty:?} {place:?}"
                    );
                }

                frame.write(0, &mut row, [0, 0]);

                assert_eq!(
                    frame.flush(&mut trace.columns, &mut row, 4),
                    Err(Error::Trace)
                );
            }
        }
    }

    #[test]
    fn fixed_columns_hold_their_pins_on_every_row() {
        let shapes = [
            Settled::Constant([1, 0]),
            Settled::Shaped(Shape::Dense((0, 9))),
            Settled::Shaped(Shape::Cadence {
                stride: 3,
                count: 4,
                origin: 2,
                values: (1, 3),
            }),
            Settled::Shaped(Shape::Segments {
                runs: (0, 2),
                values: (4, 2),
            }),
            Settled::Shaped(Shape::Sparse {
                rows: (0, 3),
                values: (6, 3),
            }),
        ];

        let places = vec![
            Place::Bit(1, 5),
            Place::Whole(0),
            Place::Bit(1, 0),
            Place::Whole(2),
            Place::Bit(3, 6),
            Place::Bit(3, 0),
        ];

        let pins = (0..)
            .zip(shapes)
            .map(|(column, shape)| Pin {
                column,
                pack: Pack::Word,
                shape,
            })
            .collect();

        let kept = Node {
            values: Columns {
                word: Some(5),
                bits: (0, 0),
            },
            ..node(Op::Commit, true)
        };

        let types = vec![
            ColumnType::B64,
            ColumnType::B8,
            ColumnType::B32,
            ColumnType::B8,
        ];

        let mut plan = planned((16, 16), vec![kept], places.clone(), types.clone(), pins);

        for value in 1..=9 {
            plan.pinned.store.push(Pack::Word, [value, 0]);
        }

        plan.pinned.runs = Cow::Borrowed(&[(0, 4), (6, 7)]);
        plan.pinned.rows = Cow::Borrowed(&[1, 8, 15]);

        let frame = Frame::new(&plan, 0);
        let mut trace = TraceBuilder::new_secret(&types, 4).unwrap().build();
        let mut held = Scratch::new(4);

        for row in 0..16 {
            frame.write(0, &mut held, [1, 0]);
            frame.pins(&plan, &mut held, row);
            frame
                .flush(&mut trace.columns, &mut held, row as usize)
                .unwrap();
        }

        frame.fix(&plan, &mut trace.columns);

        for row in 0..16 {
            assert_eq!(read(&trace.columns, places[5], row as usize), Some(1));

            for (pin, &place) in (0..5).zip(&places) {
                let value = match place {
                    Place::Bit(..) => plan.pin(pin, row) & 1,
                    Place::Whole(_) | Place::Flat(_) => plan.pin(pin, row),
                };

                assert_eq!(
                    read(&trace.columns, place, row as usize),
                    Some(value),
                    "pin {pin} on row {row}"
                );
            }
        }
    }

    #[test]
    fn control_reads_gates_and_positions_of_its_row() {
        let pins = vec![
            Pin {
                column: 0,
                pack: Pack::Word,
                shape: Settled::Shaped(Shape::Cadence {
                    stride: 2,
                    count: 3,
                    origin: 1,
                    values: (0, 2),
                }),
            },
            Pin {
                column: 0,
                pack: Pack::Word,
                shape: Settled::Constant([1, 0]),
            },
        ];

        let gated = Node {
            scope: Some(0),
            define: Gate::Pin(0),
            copy: Gate::Pin(1),
            ..node(Op::Commit, true)
        };

        let places = vec![Place::Whole(0)];
        let mut plan = planned((16, 13), vec![gated], places, vec![ColumnType::Bit], pins);

        plan.pinned.store.push(Pack::Word, [0, 0]);
        plan.pinned.store.push(Pack::Word, [1, 0]);

        plan.origins = Cow::Borrowed(&[1, 8]);
        plan.loops = Cow::Owned(vec![Loop {
            trip: 1,
            block: 2,
            origins: (0, 2),
            states: (0, 0),
            paths: (0, 0),
            clock: (0, 0),
        }]);

        let frame = Frame::new(&plan, 0);
        let mut control = Control::new(&frame);

        for gate in [Gate::Always, Gate::Never, Gate::Pin(0), Gate::Pin(1)] {
            assert!(!control.on(gate), "{gate:?} before row 0");
        }

        let positions = [
            None,
            Some((0, 0)),
            Some((0, 1)),
            Some((1, 0)),
            Some((1, 1)),
            None,
            None,
            None,
            Some((2, 0)),
            Some((2, 1)),
            Some((3, 0)),
            Some((3, 1)),
            None,
        ];

        for (row, position) in (0..).zip(positions) {
            control.read(&plan, &frame, Some(row), Some(row));

            assert!(control.on(Gate::Always) && !control.on(Gate::Never));
            assert!(control.on(Gate::Pin(1)));
            assert_eq!(control.on(Gate::Pin(0)), plan.pin(0, row) != 0, "row {row}");
            assert_eq!(control.position(0), position, "row {row}");
        }

        control.read(&plan, &frame, Some(1), Some(1));
        control.read(&plan, &frame, Some(2), None);

        assert!(control.on(Gate::Pin(0)));
        assert_eq!(control.position(0), None);
    }

    #[test]
    fn entries_keep_zero_where_no_cell_or_result_arises() {
        let (x, y, one) = (Arg::Node(0), Arg::Node(1), Arg::Const(0));

        for (lowering, args, keeps) in [
            (Lowering::Gate(kernel::Gate::Xor), [x, y], true),
            (Lowering::Gate(kernel::Gate::Xor), [x, one], false),
            (Lowering::Gate(kernel::Gate::And), [x, one], true),
            (Lowering::Add { checked: true }, [x, y], true),
            (Lowering::Sub { checked: false }, [x, one], false),
            (Lowering::Equal, [x, y], false),
            (Lowering::Quotient { remainder: false }, [x, one], false),
        ] {
            let word = Node {
                width: 32,
                ..node(Op::Commit, false)
            };

            let kernel = Kernel {
                lowering,
                width: 32,
            };

            let entry = Node {
                args: (0, 2),
                ..node(Op::Entry(kernel), false)
            };

            let nodes = vec![word, word, entry];
            let mut plan = planned((4, 4), nodes, Vec::new(), Vec::new(), Vec::new());

            plan.args = Cow::Owned(args.to_vec());
            plan.consts = Cow::Owned(vec![Const {
                value: [1, 0],
                width: 32,
                field: None,
            }]);

            let frame = Frame::new(&plan, 0);

            assert_eq!(frame.keeps_zero(2), keeps, "{kernel:?} {args:?}");
            assert_eq!(frame.groups(2), kernel.cells().count());
        }
    }

    #[test]
    fn padding_settles_past_last_change_of_its_gates() {
        let until = |end| Pin {
            column: 0,
            pack: Pack::Word,
            shape: Settled::Shaped(Shape::Dense((0, end))),
        };

        let always = Pin {
            shape: Settled::Constant([1, 0]),
            ..until(0)
        };

        let settled = |rows, node: Node, args: Vec<Arg>, path: Gate| {
            let pins = vec![until(9), until(12), always];
            let places = vec![Place::Whole(0)];
            let types = vec![ColumnType::Bit];

            let mut plan = planned(rows, vec![node], places, types, pins);

            plan.args = Cow::Owned(args);
            plan.paths = Cow::Owned(vec![Path {
                next: (0, 0),
                gate: path,
            }]);
            plan.loops = Cow::Owned(vec![Loop {
                trip: 0,
                block: 1,
                origins: (0, 0),
                states: (0, 0),
                paths: (0, 1),
                clock: (0, 0),
            }]);

            Frame::new(&plan, 0).settled
        };

        let carried = Node {
            copy: Gate::Pin(0),
            ..node(Op::Commit, true)
        };

        let state = Node {
            op: Op::State(0),
            scope: Some(0),
            ..carried
        };

        let reader = Node {
            args: (0, 1),
            ..carried
        };

        let sharing = Node {
            values: Columns {
                word: Some(0),
                bits: (0, 0),
            },
            ..carried
        };

        let path = Gate::Never;

        assert_eq!(settled((64, 5), carried, Vec::new(), path), 10);
        assert_eq!(settled((64, 20), carried, Vec::new(), path), 20);
        assert_eq!(settled((8, 5), carried, Vec::new(), path), 7);
        assert_eq!(settled((8, 8), carried, Vec::new(), path), 7);
        assert_eq!(settled((64, 5), sharing, Vec::new(), path), 13);

        assert_eq!(settled((64, 5), state, Vec::new(), Gate::Pin(1)), 13);
        assert_eq!(settled((64, 5), state, Vec::new(), Gate::Pin(2)), 63);
        assert_eq!(settled((64, 5), state, Vec::new(), Gate::Always), 63);

        assert_eq!(settled((64, 5), reader, vec![Arg::Node(0)], path), 63);
        assert_eq!(settled((64, 5), reader, vec![Arg::Const(0)], path), 10);
    }

    #[test]
    fn repeated_rows_hold_cells_of_row_copied() {
        let kept = Node {
            values: Columns {
                word: Some(0),
                bits: (0, 0),
            },
            ..node(Op::Commit, true)
        };

        let types = vec![ColumnType::B16, ColumnType::B16];
        let place = Place::Whole(0);
        let plan = planned((8, 3), vec![kept], vec![place], types.clone(), Vec::new());

        let frame = Frame::new(&plan, 0);
        let mut trace = TraceBuilder::new_secret(&types, 3).unwrap().build();
        let mut held = Scratch::new(2);

        for at in 0..4 {
            frame.write(0, &mut held, [at + 1, 0]);
            frame
                .flush(&mut trace.columns, &mut held, at as usize)
                .unwrap();
        }

        frame.repeat(&mut trace.columns, 3);

        let held: Vec<_> = (0..8).map(|row| read(&trace.columns, place, row)).collect();

        assert_eq!(held, [1, 2, 3, 4, 4, 4, 4, 4].map(Some));
        assert_eq!(read(&trace.columns, Place::Whole(1), 7), Some(0));
        assert_eq!(read(&trace.columns, place, 8), None);
    }

    #[test]
    fn fill_refuses_bad_height_and_slot_past_trace() {
        let refusal = |rows, slot| {
            let nodes = vec![node(Op::Zero, true)];
            let places = vec![Place::Whole(0)];
            let types = vec![ColumnType::B16];
            let mut plan = planned((rows, 4), nodes, places, types, Vec::new());

            plan.slots = Cow::Owned(vec![(0, slot)]);

            fill::<Block128>(&plan, Zeroizing::default(), &[]).err()
        };

        assert_eq!(refusal(8, 7), None);
        assert_eq!(refusal(8, 8), Some(Error::Trace));
        assert_eq!(refusal(12, 0), Some(Error::Rows));
    }
}
