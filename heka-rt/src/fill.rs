// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::{fmt, mem};

use hekate_core::errors;
use hekate_core::trace::{ColumnTrace, TraceBuilder};
use hekate_math::TowerField;
use hekate_program::{ProgramInstance, ProgramWitness};
use zeroize::{Zeroize, Zeroizing};

use super::field::{Limbs, Tower};
use super::frame::{self, Control, Frame, Scratch};
use super::kernel::{Kernel, Operand};
use super::plan::{Arg, Op, Plan, Rows, Strided};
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
        }
    }
}

impl std::error::Error for Error {}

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

/// Values of one row by local node, none
/// where the plan holds the value at zero.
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

struct Tape {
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

impl Tape {
    fn new(
        plan: &Plan<'_>,
        at: usize,
        frame: &Frame,
        inputs: Zeroizing<Vec<u128>>,
    ) -> Result<Self, Error> {
        let table = &plan.tables[at];
        let types = &plan.types[range(table.types)];

        let trace = match (table.native, table.rows) {
            (Some(_), _) | (None, 0) => None,
            (None, rows) if rows.is_power_of_two() => {
                let vars = rows.trailing_zeros() as usize;
                let builder = TraceBuilder::new_secret(types, vars).map_err(|_| Error::Rows)?;

                Some(builder.build())
            }
            (None, _) => return Err(Error::Rows),
        };

        let asked = match table.native {
            Some(_) => {
                let width = plan
                    .calls
                    .iter()
                    .find(|site| site.table as usize == at)
                    .map_or(0, |site| site.args.1 as usize);

                vec![[0, 0]; table.blocks as usize * width]
            }
            None => Vec::new(),
        };

        // A refill past capacity frees the old buffer unwiped.
        let (cells, operands) = plan.nodes[range(table.nodes)]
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
            trace,
            row: Scratch::new(types.len()),
            now: Held::new(table.nodes.1 as usize),
            before: Held::new(table.nodes.1 as usize),
            control: Control::new(frame),
            former: Control::new(frame),
            cells: Zeroizing::new(Vec::with_capacity(cells)),
            operands: Zeroizing::new(Vec::with_capacity(operands)),
            inputs,
            fired: vec![0; table.calls.1 as usize],
            returns: vec![Zeroizing::default(); table.calls.1 as usize],
            asked: Zeroizing::new(asked),
            answered: 0,
        })
    }
}

#[derive(Clone, Copy)]
enum Row {
    Now,
    Before,
}

struct Filler<'f> {
    plan: &'f Plan<'f>,
    natives: &'f [Native],
    frames: Vec<Frame>,
    tapes: Vec<Tape>,
}

impl Filler<'_> {
    fn block(&mut self, table: usize, block: u32, results: &mut Vec<Limbs>) -> Result<(), Error> {
        let plan = self.plan;
        let data = &plan.tables[table];
        let leaves = &plan.results[range(data.results)];

        self.tapes[table].fired.fill(0);

        results.zeroize();
        results.resize(leaves.len(), [0, 0]);

        for offset in 0..data.block {
            self.row(table, block * data.block + offset, Some((block, offset)))?;

            for (at, leaf) in leaves.iter().enumerate() {
                if leaf.ready == offset {
                    results[at] = self.read(table, leaf.arg);
                }
            }
        }

        Ok(())
    }

    fn finish(&mut self, table: usize) -> Result<(), Error> {
        let data = self.plan.tables[table];
        let settled = self.frames[table].settled;

        for row in data.block * data.blocks..data.rows.min(settled + 1) {
            self.row(table, row, None)?;
        }

        if let Some(trace) = &mut self.tapes[table].trace {
            let frame = &self.frames[table];

            frame.repeat(&mut trace.columns, settled as usize);
            frame.fix(self.plan, &mut trace.columns);
        }

        Ok(())
    }

    fn row(&mut self, table: usize, row: u32, place: Option<(u32, u32)>) -> Result<(), Error> {
        let plan = self.plan;
        let data = &plan.tables[table];
        let frame = &self.frames[table];
        let tape = &mut self.tapes[table];

        mem::swap(&mut tape.now, &mut tape.before);
        mem::swap(&mut tape.control, &mut tape.former);

        let previous = row.checked_sub(1);
        if tape.former.row != previous {
            tape.former.read(plan, frame, previous, None);
        }

        let offset = place.map(|(_, offset)| offset);

        tape.control.read(plan, frame, Some(row), offset);

        for node in range(data.nodes).map(|node| node as u32) {
            let value = self.value(table, node, row, place)?;

            let local = (node - data.nodes.0) as usize;
            let tape = &mut self.tapes[table];

            tape.now.set(local, value);

            if let Some(value) = value {
                self.frames[table].write(local, &mut tape.row, value);
            }
        }

        if let Some((block, offset)) = place {
            self.calls(table, block, offset)?;
        }

        let frame = &self.frames[table];
        let tape = &mut self.tapes[table];

        frame.pins(plan, &mut tape.row, row);

        match &mut tape.trace {
            Some(trace) => frame.flush(&mut trace.columns, &mut tape.row, row as usize),
            None => Ok(()),
        }
    }

    fn value(
        &mut self,
        table: usize,
        node: u32,
        row: u32,
        place: Option<(u32, u32)>,
    ) -> Result<Option<Limbs>, Error> {
        let plan = self.plan;
        let data = &plan.nodes[node as usize];
        let args = &plan.args[range(data.args)];

        let value = match data.op {
            Op::Input(slot) => {
                let inputs = &self.tapes[table].inputs;
                let own = match place {
                    Some(_) => Some(slotted(inputs, slot as usize, data.field)?),
                    None => None,
                };

                self.free(table, node, place, own)
            }
            Op::Fixed(series) => Some(plan.fixed(series, table, row)),
            Op::State(at) => self.state(table, node, at, place),
            Op::Hint => {
                let own = self.arg(table, args[0], Row::Now);

                self.free(table, node, place, own)
            }
            Op::Stream => {
                let own = self.element(table, node, place)?;

                self.free(table, node, place, own)
            }
            Op::Tape(at) => {
                let own = self.element(table, node, place)?;
                let control = &self.tapes[table].control;
                let binds = &plan.binds[range(plan.strided[at as usize].binds)];

                match binds.iter().any(|&gate| control.on(gate)) {
                    true => own,
                    false => self.free(table, node, place, own),
                }
            }
            Op::Returned(call) => self.returned(table, node, call, place)?,
            Op::Entry(kernel) => {
                let computed = self.entry(table, node, kernel)?;

                self.defined(table, node, computed)
            }
            Op::Gather => {
                let [at, elements @ ..] = args else {
                    return Err(Error::Miscount);
                };

                let index = match self.read(table, *at) {
                    [low, 0] => usize::try_from(low).ok(),
                    _ => None,
                };

                let computed = index
                    .and_then(|index| elements.get(index))
                    .and_then(|&element| self.arg(table, element, Row::Now));

                self.defined(table, node, computed)
            }
            Op::Commit => {
                let computed = self.arg(table, args[0], Row::Now);

                self.defined(table, node, computed)
            }
            Op::Zero => None,
        };

        Ok(value)
    }

    fn free(
        &self,
        table: usize,
        node: u32,
        place: Option<(u32, u32)>,
        own: Option<Limbs>,
    ) -> Option<Limbs> {
        let plan = self.plan;
        let data = &plan.nodes[node as usize];

        if !data.commits {
            return own;
        }

        let arises = self
            .iteration_of(table, node, place)
            .is_some_and(|iteration| plan.marks(data.guard, iteration));

        match arises {
            true => own,
            false => self.carried(table, node),
        }
    }

    fn defined(&self, table: usize, node: u32, computed: Option<Limbs>) -> Option<Limbs> {
        let data = &self.plan.nodes[node as usize];
        match !data.commits || self.tapes[table].control.on(data.define) {
            true => computed,
            false => self.carried(table, node),
        }
    }

    fn carried(&self, table: usize, node: u32) -> Option<Limbs> {
        let plan = self.plan;
        let tape = &self.tapes[table];
        let local = (node - plan.tables[table].nodes.0) as usize;

        match tape.former.on(plan.nodes[node as usize].copy) {
            true => tape.before.get(local),
            false => None,
        }
    }

    fn state(&self, table: usize, node: u32, at: u32, place: Option<(u32, u32)>) -> Option<Limbs> {
        let plan = self.plan;
        let scope = plan.nodes[node as usize].scope?;
        let looped = &plan.loops[scope as usize];

        let opening = self
            .iteration_of(table, node, place)
            .is_some_and(|iteration| iteration % (looped.trip + 1) == 0);

        if opening {
            let start = plan.states[range(looped.states)][at as usize].start;

            return self.arg(table, start, Row::Now);
        }

        let former = &self.tapes[table].former;
        let taken = plan.paths[range(looped.paths)]
            .iter()
            .find(|path| former.on(path.gate));

        match taken {
            Some(path) => {
                let next = plan.args[range(path.next)][at as usize];

                self.arg(table, next, Row::Before)
            }
            None => self.carried(table, node),
        }
    }

    fn element(
        &self,
        table: usize,
        node: u32,
        place: Option<(u32, u32)>,
    ) -> Result<Option<Limbs>, Error> {
        let plan = self.plan;
        let data = &plan.nodes[node as usize];

        let (Some(scope), Some(iteration)) = (data.scope, self.iteration_of(table, node, place))
        else {
            return Ok(None);
        };

        let step = iteration % (plan.loops[scope as usize].trip + 1);

        let Op::Tape(at) = data.op else {
            let element = plan.args[range(data.args)].get(step as usize);
            return Ok(element.and_then(|&element| self.arg(table, element, Row::Now)));
        };

        let Strided {
            first,
            base,
            stride,
            count,
            ..
        } = plan.strided[at as usize];

        let Some(read) = step.checked_sub(first).filter(|&read| read < count) else {
            return Ok(None);
        };

        let slot = i64::from(base) + i64::from(stride) * i64::from(read);
        let slot = usize::try_from(slot).map_err(|_| Error::Miscount)?;

        slotted(&self.tapes[table].inputs, slot, data.field).map(Some)
    }

    fn returned(
        &mut self,
        table: usize,
        node: u32,
        call: u32,
        place: Option<(u32, u32)>,
    ) -> Result<Option<Limbs>, Error> {
        let plan = self.plan;
        let data = &plan.nodes[node as usize];
        let site = plan.calls[call as usize];
        let first = plan.tables[table].calls.0;

        let fired = |iteration: u32| match site.owner {
            Some(_) => plan.marks(site.selector, iteration),
            None => site.selector != Rows::Never,
        };

        let fires = self.iteration_of(table, node, place).is_some_and(fired);

        let port = plan.tables[site.table as usize].pair
            && place
                .and_then(|(_, offset)| match data.scope {
                    Some(scope) => plan.position(scope, offset + 1),
                    None => Some((0, offset + 1)),
                })
                .is_some_and(|(iteration, row)| row == data.row && fired(iteration));

        if port {
            let arg = plan.args[range(site.args)]
                .get((node - site.results.0) as usize)
                .copied()
                .ok_or(Error::Miscount)?;

            return Ok(self.arg(table, arg, Row::Now));
        }

        if !fires {
            return Ok(self.carried(table, node));
        }

        if let (Some((block, offset)), true) = (place, node == site.results.0) {
            self.call(table, block, offset, call, true)?;
        }

        let results = &self.tapes[table].returns[(call - first) as usize];

        results
            .get((node - site.results.0) as usize)
            .copied()
            .map(Some)
            .ok_or(Error::Miscount)
    }

    fn calls(&mut self, table: usize, block: u32, offset: u32) -> Result<(), Error> {
        let calls = self.plan.tables[table].calls;
        for call in range(calls).map(|call| call as u32) {
            self.call(table, block, offset, call, false)?;
        }

        Ok(())
    }

    fn call(
        &mut self,
        table: usize,
        block: u32,
        offset: u32,
        call: u32,
        early: bool,
    ) -> Result<(), Error> {
        let plan = self.plan;
        let site = plan.calls[call as usize];
        let local = (call - plan.tables[table].calls.0) as usize;

        let control = &self.tapes[table].control;

        let fires = match site.owner {
            None => offset == site.row && site.selector != Rows::Never,
            Some(owner) => control.position(owner).is_some_and(|(iteration, row)| {
                row == site.row && plan.marks(site.selector, iteration)
            }),
        };

        if !fires || site.early != early {
            return Ok(());
        }

        let target = site.table as usize;
        let callee = site.first + block * site.per + self.tapes[table].fired[local];

        self.tapes[table].fired[local] += 1;

        let mut results = mem::take(&mut self.tapes[table].returns[local]);

        match plan.tables[target].native {
            Some(hooks) => self.answer(table, call, callee, hooks, &mut results)?,
            None => {
                self.feed(table, call);
                self.block(target, callee, &mut results)?;
            }
        }

        self.tapes[table].returns[local] = results;

        Ok(())
    }

    fn feed(&mut self, table: usize, call: u32) {
        let plan = self.plan;
        let site = plan.calls[call as usize];
        let target = site.table as usize;

        let mut inputs = mem::take(&mut self.tapes[target].inputs);
        inputs.zeroize();

        for &arg in &plan.args[range(site.args)] {
            let field = match arg {
                Arg::Node(at) => plan.nodes[at as usize].field,
                Arg::Const(at) => plan.consts[at as usize].field,
            };

            let value = self.read(table, arg);
            inputs.extend_from_slice(&value[..field.map_or(1, Tower::limbs) as usize]);
        }

        self.tapes[target].inputs = inputs;
    }

    fn answer(
        &mut self,
        table: usize,
        call: u32,
        callee: u32,
        hooks: u16,
        results: &mut Vec<Limbs>,
    ) -> Result<(), Error> {
        let plan = self.plan;
        let site = plan.calls[call as usize];
        let target = site.table as usize;
        let args = &plan.args[range(site.args)];

        let native = *self
            .natives
            .get(hooks as usize)
            .ok_or(Error::Unhooked { table: site.table })?;

        let mut asked = mem::take(&mut self.tapes[target].asked);

        if asked.len() != plan.tables[target].blocks as usize * args.len() {
            return Err(Error::Miscount);
        }

        let start = callee as usize * args.len();
        let slot = asked
            .get_mut(start..start + args.len())
            .ok_or(Error::Miscount)?;

        for (leaf, &arg) in slot.iter_mut().zip(args) {
            *leaf = self.read(table, arg);
        }

        results.zeroize();
        results.resize(site.results.1 as usize, [0, 0]);

        (native.call)(slot, results).map_err(|error| Error::Hook {
            table: site.table,
            error,
        })?;

        let nodes = &plan.nodes[range(site.results)];
        for (leaf, node) in results.iter().zip(nodes) {
            let fits = node.field.is_none()
                && leaf[1] == 0
                && leaf[0]
                    .checked_shr(u32::from(node.width))
                    .is_none_or(|rest| rest == 0);

            if !fits {
                return Err(Error::Hook {
                    table: site.table,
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

    fn entry(&mut self, table: usize, node: u32, kernel: Kernel) -> Result<Option<Limbs>, Error> {
        let plan = self.plan;
        let data = &plan.nodes[node as usize];
        let args = &plan.args[range(data.args)];
        let first = plan.tables[table].nodes.0;
        let local = (node - first) as usize;

        let frame = &self.frames[table];
        let Tape {
            row,
            now,
            control,
            cells,
            operands,
            ..
        } = &mut self.tapes[table];

        let held = |at: u32| now.get((at - first) as usize);

        let unchecked = kernel.zeroed() && !control.on(data.check);
        let idle = frame.keeps_zero(local)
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
                .map(|&arg| plan.operand(arg, |at| held(at).unwrap_or_default())),
        );

        cells.clear();
        cells.resize(frame.groups(local), [0, 0]);

        let result = kernel.fill(operands, cells).ok_or(Error::Narrowing)?;

        frame.cells(local, row, cells);

        Ok(Some(result))
    }

    fn iteration_of(&self, table: usize, node: u32, place: Option<(u32, u32)>) -> Option<u32> {
        let (_, offset) = place?;
        let data = &self.plan.nodes[node as usize];

        let (iteration, row) = match data.scope {
            Some(scope) => self.tapes[table].control.position(scope)?,
            None => (0, offset),
        };

        (row == data.row).then_some(iteration)
    }

    fn read(&self, table: usize, arg: Arg) -> Limbs {
        self.arg(table, arg, Row::Now).unwrap_or_default()
    }

    fn arg(&self, table: usize, arg: Arg, row: Row) -> Option<Limbs> {
        let plan = self.plan;
        match arg {
            Arg::Node(node) => {
                let tape = &self.tapes[table];
                let local = (node - plan.tables[table].nodes.0) as usize;

                match row {
                    Row::Now => tape.now.get(local),
                    Row::Before => tape.before.get(local),
                }
            }
            Arg::Const(at) => Some(plan.consts[at as usize].value),
        }
    }
}

/// Fills every table of `plan` from the main table's `inputs` row by
/// row, native tables through `natives`, and gives the instance of its
/// public slots with the witness, the called tables in build order.
///
/// # Panics
/// Plan whose ranges reach past its own arrays.
pub fn fill<F: TowerField>(
    plan: &Plan<'_>,
    mut inputs: Zeroizing<Vec<u128>>,
    natives: &[Native],
) -> Result<(ProgramInstance<F>, ProgramWitness<F>), Error> {
    let main = plan.tables.first().ok_or(Error::NoRows)?;
    let expected = plan.inputs(0);

    if inputs.len() != expected {
        return Err(Error::Inputs {
            expected: expected as u32,
            got: inputs.len() as u32,
        });
    }

    let mut frames = Vec::with_capacity(plan.tables.len());
    let mut tapes = Vec::with_capacity(plan.tables.len());

    for at in 0..plan.tables.len() {
        let own = match at {
            0 => mem::take(&mut inputs),
            _ => Zeroizing::new(Vec::with_capacity(plan.inputs(at))),
        };

        let frame = Frame::new(plan, at);

        tapes.push(Tape::new(plan, at, &frame, own)?);
        frames.push(frame);
    }

    let mut filler = Filler {
        plan,
        natives,
        frames,
        tapes,
    };

    let mut results: Zeroizing<Vec<Limbs>> = Zeroizing::default();

    filler.block(0, 0, &mut results)?;

    for table in 0..plan.tables.len() {
        if plan.tables[table].native.is_none() {
            filler.finish(table)?;
        }
    }

    let rows = main.rows as usize;
    let places = &plan.places[range(main.places)];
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
        answers.push(answered(plan, natives, table, &tape)?);
        traces.push(tape.trace);
    }

    let main = merged(plan, &mut traces, 0)?.ok_or(Error::NoRows)?;

    let mut chiplets = Vec::new();
    for (table, answer) in answers.into_iter().enumerate().skip(1) {
        let hosted = plan.tables[table].host.is_some();
        match answer {
            Some(own) => chiplets.extend(own),
            None if hosted => {}
            None => chiplets.extend(merged(plan, &mut traces, table)?),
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
    plan: &Plan<'_>,
    traces: &mut [Option<ColumnTrace>],
    table: usize,
) -> Result<Option<ColumnTrace>, Error> {
    let mut own = traces[table].take();
    for mounted in 0..plan.tables.len() {
        if plan.tables[mounted].host != Some(table as u32) {
            continue;
        }

        let Some(trace) = merged(plan, traces, mounted)? else {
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
    plan: &Plan<'_>,
    natives: &[Native],
    table: usize,
    tape: &Tape,
) -> Result<Option<Vec<ColumnTrace>>, Error> {
    let data = &plan.tables[table];
    let Some(hooks) = data.native else {
        return Ok(None);
    };

    let at = table as u32;

    if tape.answered != data.blocks {
        return Err(Error::Unanswered { table: at });
    }

    if data.rows == 0 {
        return Ok(Some(Vec::new()));
    }

    let native = natives
        .get(hooks as usize)
        .ok_or(Error::Unhooked { table: at })?;

    let traces = (native.traces)(&tape.asked, data.rows as usize)
        .map_err(|error| Error::Hook { table: at, error })?;

    match traces.len() == native.tables {
        true => Ok(Some(traces)),
        false => Err(Error::Tables { table: at }),
    }
}
