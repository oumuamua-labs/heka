// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::{fmt, mem};

use hekate_core::errors;
use hekate_core::trace::{ColumnTrace, TraceBuilder};
use hekate_math::TowerField;
use hekate_program::{ProgramInstance, ProgramWitness};
use zeroize::{Zeroize, Zeroizing};

use super::codec::Fault;
use super::field::{Limbs, Tower};
use super::frame::{self, Control, Frame, Scratch};
use super::kernel::{Kernel, Operand};
use super::plan::{Arg, Call, Node, Op, Plan, Rows, Seat, Strided, Table};
use super::shape::range;

/// Fault of the filler, a trace hekate refuses or a plan at odds with itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Table height that is no power of two or that `TraceBuilder` refuses.
    Rows,

    /// Cell past the height of its trace.
    Trace,

    /// Node or call whose arguments or results the plan miscounts.
    Miscount,

    /// Inputs other in count than the slots of the main table's tape.
    Inputs { expected: u32, got: u32 },

    /// Main table without rows.
    NoRows,

    /// Word input holding bits past its width of `width` bits.
    Wide { width: u8 },

    /// Mounted table other in height than its host.
    Mount { table: u32 },

    /// Widening into narrower field, which no lowering builds.
    Narrowing,

    /// Native table whose hooks are missing.
    Unhooked { table: u32 },

    /// Native table whose blocks some call leaves unanswered.
    Unanswered { table: u32 },

    /// Native table whose traces other in count than its native's tables.
    Tables { table: u32 },

    /// Refusal of the hooks of native `table`.
    Hook { table: u32, error: errors::Error },

    /// File that `Plan::read` refuses.
    File(Fault),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Rows => {
                f.write_str("table height that is no power of two or that `TraceBuilder` refuses")
            }
            Self::Trace => f.write_str("cell past the height of its trace"),
            Self::Miscount => {
                f.write_str("node or call whose arguments or results the plan miscounts")
            }
            Self::Inputs { expected, got } => {
                write!(f, "{got} inputs to circuit taking {expected}")
            }
            Self::NoRows => f.write_str("main table without rows"),
            Self::Wide { width } => {
                write!(f, "word input holding bits past its width of {width} bits")
            }
            Self::Mount { table } => {
                write!(f, "mounted table {table} other in height than its host")
            }
            Self::Narrowing => f.write_str("widening into narrower field"),
            Self::Unhooked { table } => write!(f, "native table {table} without hooks"),
            Self::Unanswered { table } => {
                write!(f, "native table {table} with blocks no call answers")
            }
            Self::Tables { table } => {
                write!(
                    f,
                    "native table {table} filling other count of traces than its tables"
                )
            }
            Self::Hook { table, error } => {
                write!(f, "hooks of native table {table} refuse: {error}")
            }
            Self::File(fault) => fault.fmt(f),
        }
    }
}

impl std::error::Error for Error {}

impl From<Fault> for Error {
    fn from(fault: Fault) -> Self {
        Self::File(fault)
    }
}

/// Rust side of one native table, one call's results
/// from its arguments and the table's traces.
#[derive(Clone, Copy)]
pub struct Native {
    /// Writes one call's results from its arguments.
    pub call: fn(&[Limbs], &mut [Limbs]) -> errors::Result<()>,

    /// Fills the table's traces in the given rows
    /// from every call's arguments, in block order.
    pub traces: fn(&[Limbs], usize) -> errors::Result<Vec<ColumnTrace>>,

    /// Traces `traces` gives, one per table of the native.
    pub tables: usize,
}

/// Values of one row by node, none where the plan holds the value at zero.
struct Held {
    values: Zeroizing<Vec<Limbs>>,
    live: Vec<bool>,
}

impl Held {
    fn new(nodes: usize) -> Self {
        Self {
            values: Zeroizing::new(vec![[0, 0]; nodes]),
            live: vec![false; nodes],
        }
    }

    fn get(&self, node: usize) -> Option<Limbs> {
        self.live[node].then(|| self.values[node])
    }

    fn set(&mut self, node: usize, value: Option<Limbs>) {
        self.live[node] = value.is_some();

        if let Some(value) = value {
            self.values[node] = value;
        }
    }
}

/// Walk over the rows of one table, with its part of the plan
/// and the values of the row it fills and the row before it.
struct Tape<'f> {
    table: &'f Table,
    seat: &'f Seat,
    frame: Frame,
    trace: Option<ColumnTrace>,
    row: Scratch,
    now: Held,
    before: Held,
    control: Control,

    /// Control of the row before in the trace,
    /// whichever row was filled before in time.
    former: Control,

    cells: Zeroizing<Vec<Limbs>>,
    operands: Zeroizing<Vec<Operand>>,
    inputs: Zeroizing<Vec<u128>>,
    fired: Vec<u32>,
    returns: Vec<Zeroizing<Vec<Limbs>>>,
    asked: Zeroizing<Vec<Limbs>>,
    answered: u32,
}

impl<'f> Tape<'f> {
    fn new(plan: &'f Plan, at: usize, inputs: Zeroizing<Vec<u128>>) -> Result<Self, Error> {
        let table = &plan.tables[at];
        let seat = &plan.seats[at];
        let frame = Frame::new(table, seat);

        let trace = match (seat.native, seat.rows) {
            (Some(_), _) | (None, 0) => None,
            (None, rows) if rows.is_power_of_two() => {
                let vars = rows.trailing_zeros() as usize;
                let builder =
                    TraceBuilder::new_secret(&frame.types, vars).map_err(|_| Error::Rows)?;

                Some(builder.build())
            }
            (None, _) => return Err(Error::Rows),
        };

        let asked = match seat.native {
            Some(_) => {
                let width = plan
                    .seats
                    .iter()
                    .zip(&plan.tables)
                    .flat_map(|(seat, caller)| seat.calls.iter().zip(&caller.calls))
                    .find(|&(&(called, _), _)| called as usize == at)
                    .map_or(0, |(_, site)| site.args.1 as usize);

                vec![[0, 0]; seat.blocks as usize * width]
            }
            None => Vec::new(),
        };

        // A refill past capacity frees the old buffer unwiped.
        let (cells, operands) = table
            .nodes
            .iter()
            .filter_map(|node| match node.op {
                Op::Entry(kernel) => Some((kernel, node.args.1)),
                _ => None,
            })
            .fold((0, 0), |(cells, operands), (kernel, count)| {
                (
                    cells.max(kernel.cells().count()),
                    operands.max(count as usize),
                )
            });

        Ok(Self {
            table,
            seat,
            trace,
            row: Scratch::new(frame.types.len()),
            now: Held::new(table.nodes.len()),
            before: Held::new(table.nodes.len()),
            control: Control::new(table, seat),
            former: Control::new(table, seat),
            cells: Zeroizing::new(Vec::with_capacity(cells)),
            operands: Zeroizing::new(Vec::with_capacity(operands)),
            inputs,
            fired: vec![0; table.calls.len()],
            returns: vec![Zeroizing::default(); table.calls.len()],
            asked: Zeroizing::new(asked),
            answered: 0,
            frame,
        })
    }

    fn open(&mut self, row: u32, offset: Option<u32>) {
        mem::swap(&mut self.now, &mut self.before);
        mem::swap(&mut self.control, &mut self.former);

        let previous = row.checked_sub(1);
        if self.former.row != previous {
            self.former
                .read(self.table, self.seat, &self.frame, previous, None);
        }

        self.control
            .read(self.table, self.seat, &self.frame, Some(row), offset);
    }

    fn step(&mut self, at: usize, row: u32, offset: Option<u32>) -> Result<(), Error> {
        let value = self.value(at, row, offset)?;

        self.now.set(at, value);

        if let Some(value) = value {
            self.frame.write(at, &mut self.row, value);
        }

        Ok(())
    }

    fn close(&mut self, row: u32) -> Result<(), Error> {
        self.frame.pins(self.seat, &mut self.row, row);

        match &mut self.trace {
            Some(trace) => self
                .frame
                .flush(&mut trace.columns, &mut self.row, row as usize),
            None => Ok(()),
        }
    }

    fn value(&mut self, at: usize, row: u32, offset: Option<u32>) -> Result<Option<Limbs>, Error> {
        let table = self.table;
        let node = &table.nodes[at];
        let args = &table.args[range(node.args)];

        let value = match node.op {
            Op::Input(slot) => {
                let own = match offset {
                    Some(_) => Some(slotted(&self.inputs, slot as usize, node.field)?),
                    None => None,
                };

                self.free(at, node, offset, own)
            }
            Op::Fixed(series) => Some(table.fixed(series, self.seat.blocks, row)),
            Op::State(state) => self.state(at, node, state, offset),
            Op::Hint => self.free(at, node, offset, self.arg(args[0], Row::Now)),
            Op::Stream => self.free(at, node, offset, self.element(node, offset)?),
            Op::Tape(stream) => {
                let own = self.element(node, offset)?;
                let binds = &table.binds[range(table.strided[stream as usize].binds)];

                match binds.iter().any(|&gate| self.control.on(gate)) {
                    true => own,
                    false => self.free(at, node, offset, own),
                }
            }
            Op::Returned(call) => self.returned(at, node, call as usize, offset)?,
            Op::Entry(kernel) => {
                let computed = self.entry(at, node, kernel)?;

                self.defined(at, node, computed)
            }
            Op::Gather => {
                let [index, elements @ ..] = args else {
                    return Err(Error::Miscount);
                };

                let index = match self.read(*index) {
                    [low, 0] => usize::try_from(low).ok(),
                    _ => None,
                };

                let computed = index
                    .and_then(|index| elements.get(index))
                    .and_then(|&element| self.arg(element, Row::Now));

                self.defined(at, node, computed)
            }
            Op::Commit => self.defined(at, node, self.arg(args[0], Row::Now)),
            Op::Zero => None,
        };

        Ok(value)
    }

    fn free(
        &self,
        at: usize,
        node: &Node,
        offset: Option<u32>,
        own: Option<Limbs>,
    ) -> Option<Limbs> {
        if !node.commits {
            return own;
        }

        let arises = self
            .iteration_of(node, offset)
            .is_some_and(|iteration| self.table.marks(node.guard, iteration));

        match arises {
            true => own,
            false => self.carried(at, node),
        }
    }

    fn defined(&self, at: usize, node: &Node, computed: Option<Limbs>) -> Option<Limbs> {
        match !node.commits || self.control.on(node.define) {
            true => computed,
            false => self.carried(at, node),
        }
    }

    fn carried(&self, at: usize, node: &Node) -> Option<Limbs> {
        match self.former.on(node.copy) {
            true => self.before.get(at),
            false => None,
        }
    }

    fn state(&self, at: usize, node: &Node, state: u32, offset: Option<u32>) -> Option<Limbs> {
        let table = self.table;
        let looped = &table.loops[node.scope? as usize];

        let opening = self
            .iteration_of(node, offset)
            .is_some_and(|iteration| iteration % (looped.trip + 1) == 0);

        if opening {
            let start = table.states[range(looped.states)][state as usize].start;

            return self.arg(start, Row::Now);
        }

        let taken = table.paths[range(looped.paths)]
            .iter()
            .find(|path| self.former.on(path.gate));

        match taken {
            Some(path) => {
                let next = table.args[range(path.next)][state as usize];

                self.arg(next, Row::Before)
            }
            None => self.carried(at, node),
        }
    }

    fn element(&self, node: &Node, offset: Option<u32>) -> Result<Option<Limbs>, Error> {
        let table = self.table;

        let (Some(scope), Some(iteration)) = (node.scope, self.iteration_of(node, offset)) else {
            return Ok(None);
        };

        let step = iteration % (table.loops[scope as usize].trip + 1);

        let Op::Tape(stream) = node.op else {
            let element = table.args[range(node.args)].get(step as usize);
            return Ok(element.and_then(|&element| self.arg(element, Row::Now)));
        };

        let Strided {
            first,
            base,
            stride,
            count,
            ..
        } = table.strided[stream as usize];

        let Some(read) = step.checked_sub(first).filter(|&read| read < count) else {
            return Ok(None);
        };

        let slot = i64::from(base) + i64::from(stride) * i64::from(read);
        let slot = usize::try_from(slot).map_err(|_| Error::Miscount)?;

        slotted(&self.inputs, slot, node.field).map(Some)
    }

    fn returned(
        &self,
        at: usize,
        node: &Node,
        call: usize,
        offset: Option<u32>,
    ) -> Result<Option<Limbs>, Error> {
        let table = self.table;
        let site = &table.calls[call];
        let result = at - site.results.0 as usize;

        let fired = |iteration: u32| match site.owner {
            Some(_) => table.marks(site.selector, iteration),
            None => site.selector != Rows::Never,
        };

        let port = site.pair
            && offset
                .and_then(|offset| match node.scope {
                    Some(scope) => table.position(scope, offset + 1),
                    None => Some((0, offset + 1)),
                })
                .is_some_and(|(iteration, row)| row == node.row && fired(iteration));

        if port {
            let arg = table.args[range(site.args)]
                .get(result)
                .copied()
                .ok_or(Error::Miscount)?;

            return Ok(self.arg(arg, Row::Now));
        }

        if !self.iteration_of(node, offset).is_some_and(fired) {
            return Ok(self.carried(at, node));
        }

        self.returns[call]
            .get(result)
            .copied()
            .map(Some)
            .ok_or(Error::Miscount)
    }

    fn entry(&mut self, at: usize, node: &Node, kernel: Kernel) -> Result<Option<Limbs>, Error> {
        let Self {
            table,
            frame,
            row,
            now,
            control,
            cells,
            operands,
            ..
        } = self;

        let args = &table.args[range(node.args)];

        let held = |at: u32| now.get(at as usize);

        let unchecked = kernel.zeroed() && !control.on(node.check);
        let idle = frame.keeps_zero(at)
            && args.iter().all(|&arg| match arg {
                Arg::Node(at) => held(at).is_none(),
                Arg::Const(_) => true,
            });

        if unchecked || idle {
            return Ok(None);
        }

        operands.clear();
        operands.extend(
            args.iter()
                .map(|&arg| table.operand(arg, |at| held(at).unwrap_or_default())),
        );

        cells.clear();
        cells.resize(frame.groups(at), [0, 0]);

        let result = kernel.fill(operands, cells).ok_or(Error::Narrowing)?;

        frame.cells(at, row, cells);

        Ok(Some(result))
    }

    fn iteration_of(&self, node: &Node, offset: Option<u32>) -> Option<u32> {
        let (iteration, row) = match node.scope {
            Some(scope) => self.control.position(scope)?,
            None => (0, offset?),
        };

        (row == node.row).then_some(iteration)
    }

    fn read(&self, arg: Arg) -> Limbs {
        self.arg(arg, Row::Now).unwrap_or_default()
    }

    fn arg(&self, arg: Arg, row: Row) -> Option<Limbs> {
        match (arg, row) {
            (Arg::Node(node), Row::Now) => self.now.get(node as usize),
            (Arg::Node(node), Row::Before) => self.before.get(node as usize),
            (Arg::Const(at), _) => Some(self.table.consts[at as usize].value),
        }
    }
}

/// Row an operand is read on, the one being filled or the one before it.
#[derive(Clone, Copy)]
enum Row {
    Now,
    Before,
}

/// Walks over all tables, with the natives they call. A call fills
/// its callee's block before the caller's row goes on.
struct Filler<'f> {
    natives: &'f [Native],
    tapes: Vec<Tape<'f>>,
}

impl Filler<'_> {
    fn block(&mut self, at: usize, block: u32, results: &mut Vec<Limbs>) -> Result<(), Error> {
        let table = self.tapes[at].table;

        self.tapes[at].fired.fill(0);

        results.zeroize();
        results.resize(table.results.len(), [0, 0]);

        for offset in 0..table.block {
            self.row(at, block * table.block + offset, Some((block, offset)))?;

            for (result, leaf) in results.iter_mut().zip(&table.results) {
                if leaf.ready == offset {
                    *result = self.tapes[at].read(leaf.arg);
                }
            }
        }

        Ok(())
    }

    fn finish(&mut self, at: usize) -> Result<(), Error> {
        let Tape {
            table, seat, frame, ..
        } = &self.tapes[at];

        let settled = frame.settled;

        for row in table.block * seat.blocks..seat.rows.min(settled + 1) {
            self.row(at, row, None)?;
        }

        let Tape {
            seat, frame, trace, ..
        } = &mut self.tapes[at];

        if let Some(trace) = trace {
            frame.repeat(&mut trace.columns, settled as usize);
            frame.fix(seat, &mut trace.columns);
        }

        Ok(())
    }

    fn row(&mut self, at: usize, row: u32, place: Option<(u32, u32)>) -> Result<(), Error> {
        let table = self.tapes[at].table;
        let offset = place.map(|(_, offset)| offset);

        self.tapes[at].open(row, offset);

        for (node, data) in table.nodes.iter().enumerate() {
            if let (Op::Returned(call), Some((block, offset))) = (data.op, place)
                && table.calls[call as usize].results.0 as usize == node
            {
                self.call(at, block, offset, call as usize, true)?;
            }

            self.tapes[at].step(node, row, offset)?;
        }

        if let Some((block, offset)) = place {
            for call in 0..table.calls.len() {
                self.call(at, block, offset, call, false)?;
            }
        }

        self.tapes[at].close(row)
    }

    fn call(
        &mut self,
        caller: usize,
        block: u32,
        offset: u32,
        call: usize,
        early: bool,
    ) -> Result<(), Error> {
        let tape = &mut self.tapes[caller];
        let site = &tape.table.calls[call];

        let fires = match site.owner {
            None => offset == site.row && site.selector != Rows::Never,
            Some(owner) => tape
                .control
                .position(owner)
                .is_some_and(|(iteration, row)| {
                    row == site.row && tape.table.marks(site.selector, iteration)
                }),
        };

        if !fires || site.early != early {
            return Ok(());
        }

        let (target, first) = tape.seat.calls[call];
        let target = target as usize;
        let callee = first + block * site.per + tape.fired[call];

        tape.fired[call] += 1;

        let mut results = mem::take(&mut tape.returns[call]);

        match self.tapes[target].seat.native {
            Some(hooks) => self.answer(caller, site, target, callee, hooks, &mut results)?,
            None => {
                self.feed(caller, site, target);
                self.block(target, callee, &mut results)?;
            }
        }

        self.tapes[caller].returns[call] = results;

        Ok(())
    }

    fn feed(&mut self, caller: usize, site: &Call, target: usize) {
        let mut inputs = mem::take(&mut self.tapes[target].inputs);
        inputs.zeroize();

        let tape = &self.tapes[caller];
        let table = tape.table;

        for &arg in &table.args[range(site.args)] {
            let field = match arg {
                Arg::Node(at) => table.nodes[at as usize].field,
                Arg::Const(at) => table.consts[at as usize].field,
            };

            let value = tape.read(arg);
            inputs.extend_from_slice(&value[..field.map_or(1, Tower::limbs) as usize]);
        }

        self.tapes[target].inputs = inputs;
    }

    fn answer(
        &mut self,
        caller: usize,
        site: &Call,
        target: usize,
        callee: u32,
        hooks: u16,
        results: &mut Vec<Limbs>,
    ) -> Result<(), Error> {
        let called = target as u32;
        let native = *self
            .natives
            .get(hooks as usize)
            .ok_or(Error::Unhooked { table: called })?;

        let mut asked = mem::take(&mut self.tapes[target].asked);

        let tape = &self.tapes[caller];
        let args = &tape.table.args[range(site.args)];

        if asked.len() != self.tapes[target].seat.blocks as usize * args.len() {
            return Err(Error::Miscount);
        }

        let start = callee as usize * args.len();
        let slot = asked
            .get_mut(start..start + args.len())
            .ok_or(Error::Miscount)?;

        for (leaf, &arg) in slot.iter_mut().zip(args) {
            *leaf = tape.read(arg);
        }

        results.zeroize();
        results.resize(site.results.1 as usize, [0, 0]);

        (native.call)(slot, results).map_err(|error| Error::Hook {
            table: called,
            error,
        })?;

        let nodes = &tape.table.nodes[range(site.results)];
        for (leaf, node) in results.iter().zip(nodes) {
            let fits = node.field.is_none()
                && leaf[1] == 0
                && leaf[0]
                    .checked_shr(u32::from(node.width))
                    .is_none_or(|rest| rest == 0);

            if !fits {
                return Err(Error::Hook {
                    table: called,
                    error: errors::Error::Protocol {
                        protocol: "native",
                        message: "result past the width of its word",
                    },
                });
            }
        }

        self.tapes[target].asked = asked;
        self.tapes[target].answered += 1;

        Ok(())
    }
}

/// Fills every table of `plan` from the main table's `inputs` row by
/// row, native tables through `natives`, and gives the instance of its
/// public slots with the witness, the called tables in table order.
///
/// # Errors
/// Inputs other in count than the main table takes, native missing or
/// failing, plan at odds with itself, or table height hekate refuses.
/// Failed assertions give no error, and the trace then breaks a constraint.
///
/// # Panics
/// Plan whose ranges reach past its own arrays.
pub fn witness<F: TowerField>(
    plan: &Plan,
    mut inputs: Zeroizing<Vec<u128>>,
    natives: &[Native],
) -> Result<(ProgramInstance<F>, ProgramWitness<F>), Error> {
    let main = plan.tables.first().ok_or(Error::NoRows)?;
    let expected = main.inputs();

    if inputs.len() != expected {
        return Err(Error::Inputs {
            expected: expected as u32,
            got: inputs.len() as u32,
        });
    }

    let mut tapes = Vec::with_capacity(plan.tables.len());
    for (at, table) in plan.tables.iter().enumerate() {
        let own = match at {
            0 => mem::take(&mut inputs),
            _ => Zeroizing::new(Vec::with_capacity(table.inputs())),
        };

        tapes.push(Tape::new(plan, at, own)?);
    }

    let mut filler = Filler { natives, tapes };

    let mut results: Zeroizing<Vec<Limbs>> = Zeroizing::default();

    filler.block(0, 0, &mut results)?;

    for (table, seat) in plan.seats.iter().enumerate() {
        if seat.native.is_none() {
            filler.finish(table)?;
        }
    }

    let rows = plan.seats[0].rows as usize;
    let places = &filler.tapes[0].frame.places;
    let trace = filler.tapes[0].trace.as_ref().ok_or(Error::NoRows)?;

    let publics = plan
        .slots
        .iter()
        .map(|&(column, row)| {
            frame::read(&trace.columns, places[column as usize], row as usize)
                .map(F::from)
                .ok_or(Error::Trace)
        })
        .collect::<Result<Vec<_>, _>>()?;

    let mut answers = Vec::with_capacity(plan.tables.len());
    let mut traces = Vec::with_capacity(plan.tables.len());

    for (table, tape) in filler.tapes.into_iter().enumerate() {
        answers.push(answered(natives, table, &tape)?);
        traces.push(tape.trace);
    }

    let main = merged(&plan.seats, &mut traces, 0)?.ok_or(Error::NoRows)?;

    let mut chiplets = Vec::new();
    for (table, answer) in answers.into_iter().enumerate().skip(1) {
        let hosted = plan.seats[table].host.is_some();
        match answer {
            Some(own) => chiplets.extend(own),
            None if hosted => {}
            None => chiplets.extend(merged(&plan.seats, &mut traces, table)?),
        }
    }

    let witness = ProgramWitness::new(main).with_chiplets(chiplets);

    Ok((ProgramInstance::new(rows, publics), witness))
}

/// Passes word input `value` on when it holds no bit past `width`,
/// the range that Rust's next wider integer leaves open.
pub fn word(value: u128, width: u8) -> Result<u128, Error> {
    match value.checked_shr(u32::from(width)) {
        Some(0) | None => Ok(value),
        Some(_) => Err(Error::Wide { width }),
    }
}

/// Reads the leaf on `slot` of tape `inputs`, two slots,
/// low half first, for an element of `gf256`.
fn slotted(inputs: &[u128], slot: usize, field: Option<Tower>) -> Result<Limbs, Error> {
    let low = inputs.get(slot).copied().ok_or(Error::Miscount)?;
    match field {
        Some(Tower::B256) => {
            let high = inputs.get(slot + 1).copied().ok_or(Error::Miscount)?;

            Ok([low, high])
        }
        _ => Ok([low, 0]),
    }
}

/// Takes the trace of `table` with each table it hosts appended in table
/// order, as `Circuit::mount` appends their columns, theirs merged first.
fn merged(
    seats: &[Seat],
    traces: &mut [Option<ColumnTrace>],
    table: usize,
) -> Result<Option<ColumnTrace>, Error> {
    let mut own = traces[table].take();
    for (mounted, seat) in seats.iter().enumerate() {
        if seat.host != Some(table as u32) {
            continue;
        }

        let Some(trace) = merged(seats, traces, mounted)? else {
            continue;
        };

        let fault = Error::Mount {
            table: mounted as u32,
        };

        let host = own.as_mut().ok_or(fault)?;
        for column in trace.into_columns() {
            host.add_column(column).map_err(|_| fault)?;
        }
    }

    Ok(own)
}

/// Takes the traces `table` fills from the calls
/// `tape` recorded, none where Heka nodes fill it.
fn answered(
    natives: &[Native],
    table: usize,
    tape: &Tape,
) -> Result<Option<Vec<ColumnTrace>>, Error> {
    let seat = tape.seat;

    let Some(hooks) = seat.native else {
        return Ok(None);
    };

    let at = table as u32;

    if tape.answered != seat.blocks {
        return Err(Error::Unanswered { table: at });
    }

    if seat.rows == 0 {
        return Ok(Some(Vec::new()));
    }

    let native = natives
        .get(hooks as usize)
        .ok_or(Error::Unhooked { table: at })?;

    let traces = (native.traces)(&tape.asked, seat.rows as usize)
        .map_err(|error| Error::Hook { table: at, error })?;

    match traces.len() == native.tables {
        true => Ok(Some(traces)),
        false => Err(Error::Tables { table: at }),
    }
}
