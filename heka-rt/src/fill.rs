// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::{fmt, mem};

use hekate_core::errors;
use hekate_core::trace::{ColumnTrace, ColumnType, TraceBuilder};
use hekate_math::{Bit, Block8, Block16, Block32, Block64, Block128, Flat, TowerField};
use hekate_program::{ProgramInstance, ProgramWitness};
use zeroize::{Zeroize, Zeroizing};

use super::divide;
use super::field::{self, Limbs, Tower};
use super::kernel::{Cell, Kernel, Operand};
use super::plan::{Arg, Columns, Node, Op, Place, Plan, Rows, Strided};
use super::shape::range;

/// Fault of the filler, a trace hekate refuses or a plan at odds with itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Table height `TraceBuilder` refuses.
    Rows,

    /// Cell `TraceBuilder` refuses to set.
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
            Self::Rows => f.write_str("table height `TraceBuilder` refuses"),
            Self::Trace => f.write_str("cell `TraceBuilder` refuses to set"),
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

struct Tape {
    builder: Option<TraceBuilder>,
    flat: Vec<bool>,
    row: Zeroizing<Vec<u128>>,
    now: Zeroizing<Vec<Limbs>>,
    before: Zeroizing<Vec<Limbs>>,
    cells: Zeroizing<Vec<Limbs>>,
    operands: Zeroizing<Vec<Operand>>,
    inputs: Zeroizing<Vec<u128>>,
    fired: Vec<u32>,
    returns: Vec<Zeroizing<Vec<Limbs>>>,
    asked: Zeroizing<Vec<Limbs>>,
    answered: u32,
}

impl Tape {
    fn new(plan: &Plan<'_>, at: usize, inputs: Zeroizing<Vec<u128>>) -> Result<Self, Error> {
        let table = &plan.tables[at];
        let types = &plan.types[range(table.types)];

        let builder = match (table.native, table.rows) {
            (Some(_), _) | (None, 0) => None,
            (None, rows) => {
                let vars = rows.trailing_zeros() as usize;

                Some(TraceBuilder::new_secret(types, vars).map_err(|_| Error::Rows)?)
            }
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

        let mut flat = vec![false; types.len()];
        for &place in &plan.places[range(table.places)] {
            if let Place::Flat(column) = place {
                flat[column as usize] = true;
            }
        }

        // A refill past capacity frees the old buffer unwiped.
        let (cells, operands) = plan.nodes[range(table.nodes)]
            .iter()
            .filter_map(|node| match node.op {
                Op::Entry(kernel) | Op::Computed(kernel) => Some((kernel, node.args.1)),
                _ => None,
            })
            .fold((0, 0), |(cells, operands), (kernel, count)| {
                (
                    cells.max(kernel.cells().count()),
                    operands.max(count as usize),
                )
            });

        Ok(Self {
            builder,
            flat,
            row: Zeroizing::new(vec![0; types.len()]),
            now: Zeroizing::new(vec![[0, 0]; table.nodes.1 as usize]),
            before: Zeroizing::new(vec![[0, 0]; table.nodes.1 as usize]),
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
    tapes: Vec<Tape>,
    publics: Vec<u128>,
    order: Vec<u32>,
    next: usize,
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
                    results[at] = self.arg(table, leaf.arg, Row::Now);
                }
            }
        }

        Ok(())
    }

    fn padding(&mut self, table: usize) -> Result<(), Error> {
        let data = self.plan.tables[table];
        for row in data.block * data.blocks..data.rows {
            self.row(table, row, None)?;
        }

        Ok(())
    }

    fn row(&mut self, table: usize, row: u32, place: Option<(u32, u32)>) -> Result<(), Error> {
        let plan = self.plan;
        let data = &plan.tables[table];
        let places = &plan.places[range(data.places)];

        let tape = &mut self.tapes[table];

        mem::swap(&mut tape.now, &mut tape.before);
        tape.row.fill(0);

        for node in range(data.nodes).map(|node| node as u32) {
            let value = match plan.nodes[node as usize].op {
                Op::Input(slot) => {
                    let inputs = &self.tapes[table].inputs;
                    let field = plan.nodes[node as usize].field;

                    let leaf = match place {
                        Some(_) => slotted(inputs, slot as usize, field)?,
                        None => [0, 0],
                    };

                    self.free(table, node, row, place, leaf)
                }
                _ => self.value(table, node, row, place)?,
            };

            let tape = &mut self.tapes[table];
            let Node {
                commits,
                values,
                field,
                ..
            } = plan.nodes[node as usize];

            tape.now[(node - data.nodes.0) as usize] = value;

            if commits {
                write(&mut tape.row, places, values, field, value);
            }
        }

        if let Some((block, offset)) = place {
            self.calls(table, block, offset)?;
        }

        let tape = &mut self.tapes[table];

        for pin in range(data.pins).map(|pin| pin as u32) {
            let column = plan.pins[pin as usize].column;
            put(&mut tape.row, places[column as usize], plan.pin(pin, row));
        }

        let types = &plan.types[range(data.types)];

        if let Some(builder) = &mut tape.builder {
            flush(builder, types, &tape.flat, &tape.row, row)?;
        }

        if table == 0 {
            while let Some(&slot) = self.order.get(self.next)
                && plan.slots[slot as usize].1 == row
            {
                let (column, _) = plan.slots[slot as usize];

                self.publics[slot as usize] = read(&tape.row, types, places[column as usize]);
                self.next += 1;
            }
        }

        Ok(())
    }

    fn value(
        &mut self,
        table: usize,
        node: u32,
        row: u32,
        place: Option<(u32, u32)>,
    ) -> Result<Limbs, Error> {
        let plan = self.plan;
        let data = plan.nodes[node as usize];
        let args = &plan.args[range(data.args)];

        let value = match data.op {
            Op::Fixed(series) => plan.fixed(series, table, row),
            Op::State(at) => self.state(table, node, at, row, place),
            Op::Hint => {
                let own = self.arg(table, args[0], Row::Now);

                self.free(table, node, row, place, own)
            }
            Op::Stream | Op::Tape(_) => {
                let own = self.element(table, node, place)?;

                self.free(table, node, row, place, own)
            }
            Op::Returned(call) => self.returned(table, node, call, row, place)?,
            Op::Computed(kernel) => self.computed(table, node, kernel, row, place)?,
            Op::Divide { remainder } => self.divide(table, node, remainder, row, place)?,
            Op::Entry(kernel) => {
                let computed = self.entry(table, node, kernel, row)?;

                self.defined(table, node, row, computed)
            }
            Op::Gather => {
                let [at, elements @ ..] = args else {
                    return Err(Error::Miscount);
                };

                let index = match self.arg(table, *at, Row::Now) {
                    [low, 0] => usize::try_from(low).ok(),
                    _ => None,
                };

                let computed = match index.and_then(|index| elements.get(index)) {
                    Some(&element) => self.arg(table, element, Row::Now),
                    None => [0, 0],
                };

                self.defined(table, node, row, computed)
            }
            Op::Commit => {
                let computed = self.arg(table, args[0], Row::Now);

                self.defined(table, node, row, computed)
            }
            Op::Input(_) | Op::Zero => [0, 0],
        };

        Ok(value)
    }

    fn free(
        &self,
        table: usize,
        node: u32,
        row: u32,
        place: Option<(u32, u32)>,
        own: Limbs,
    ) -> Limbs {
        let plan = self.plan;
        let data = plan.nodes[node as usize];

        if !data.commits {
            return own;
        }

        let arises = place
            .and_then(|(_, offset)| self.iteration_of(node, offset))
            .is_some_and(|iteration| plan.marks(data.guard, iteration));

        match arises {
            true => own,
            false => self.carried(table, node, row),
        }
    }

    fn defined(&self, table: usize, node: u32, row: u32, computed: Limbs) -> Limbs {
        let plan = self.plan;
        let data = plan.nodes[node as usize];

        if !data.commits {
            return computed;
        }

        match plan.on(data.define, row) {
            true => computed,
            false => self.carried(table, node, row),
        }
    }

    fn carried(&self, table: usize, node: u32, row: u32) -> Limbs {
        let plan = self.plan;
        let copy = plan.nodes[node as usize].copy;
        let first = plan.tables[table].nodes.0;

        match row.checked_sub(1) {
            Some(previous) if plan.on(copy, previous) => {
                self.tapes[table].before[(node - first) as usize]
            }
            _ => [0, 0],
        }
    }

    fn state(
        &self,
        table: usize,
        node: u32,
        at: u32,
        row: u32,
        place: Option<(u32, u32)>,
    ) -> Limbs {
        let plan = self.plan;

        let Some(scope) = plan.nodes[node as usize].scope else {
            return [0, 0];
        };

        let looped = &plan.loops[scope as usize];
        let start = plan.states[range(looped.states)][at as usize].start;

        let opening = place
            .and_then(|(_, offset)| self.iteration_of(node, offset))
            .is_some_and(|iteration| iteration % (looped.trip + 1) == 0);

        if opening {
            return self.arg(table, start, Row::Now);
        }

        if let Some(previous) = row.checked_sub(1) {
            for path in &plan.paths[range(looped.paths)] {
                if plan.on(path.gate, previous) {
                    let next = plan.args[range(path.next)][at as usize];
                    return self.arg(table, next, Row::Before);
                }
            }
        }

        self.carried(table, node, row)
    }

    fn element(&self, table: usize, node: u32, place: Option<(u32, u32)>) -> Result<Limbs, Error> {
        let plan = self.plan;
        let data = plan.nodes[node as usize];

        let (Some((_, offset)), Some(scope)) = (place, data.scope) else {
            return Ok([0, 0]);
        };

        let Some(iteration) = self.iteration_of(node, offset) else {
            return Ok([0, 0]);
        };

        let step = iteration % (plan.loops[scope as usize].trip + 1);

        let Op::Tape(at) = data.op else {
            return Ok(match plan.args[range(data.args)].get(step as usize) {
                Some(&element) => self.arg(table, element, Row::Now),
                None => [0, 0],
            });
        };

        let Strided {
            first,
            base,
            stride,
            count,
        } = plan.strided[at as usize];

        let Some(read) = step.checked_sub(first).filter(|&read| read < count) else {
            return Ok([0, 0]);
        };

        let slot = i64::from(base) + i64::from(stride) * i64::from(read);
        let slot = usize::try_from(slot).map_err(|_| Error::Miscount)?;

        slotted(&self.tapes[table].inputs, slot, data.field)
    }

    fn returned(
        &mut self,
        table: usize,
        node: u32,
        call: u32,
        row: u32,
        place: Option<(u32, u32)>,
    ) -> Result<Limbs, Error> {
        let plan = self.plan;
        let site = plan.calls[call as usize];
        let first = plan.tables[table].calls.0;

        let fired = |iteration: u32| match site.owner {
            Some(_) => plan.marks(site.selector, iteration),
            None => site.selector != Rows::Never,
        };

        let fires = place
            .and_then(|(_, offset)| self.iteration_of(node, offset))
            .is_some_and(fired);

        let port = plan.tables[site.table as usize].pair
            && place
                .and_then(|(_, offset)| self.iteration_of(node, offset + 1))
                .is_some_and(fired);

        if port {
            let arg = plan.args[range(site.args)]
                .get((node - site.results.0) as usize)
                .copied()
                .ok_or(Error::Miscount)?;

            return Ok(self.arg(table, arg, Row::Now));
        }

        if !fires {
            return Ok(self.carried(table, node, row));
        }

        if let (Some((block, offset)), true) = (place, node == site.results.0) {
            self.call(table, block, offset, call, true)?;
        }

        let results = &self.tapes[table].returns[(call - first) as usize];

        results
            .get((node - site.results.0) as usize)
            .copied()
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

        let iteration = match site.owner {
            None => (offset == site.row && site.selector != Rows::Never).then_some(0),
            Some(owner) => plan.iteration(owner, offset).filter(|&iteration| {
                let start = plan.start(owner, iteration);

                offset == start + site.row && plan.marks(site.selector, iteration)
            }),
        };

        if iteration.is_none() || site.early != early {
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

            let value = self.arg(table, arg, Row::Now);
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
            *leaf = self.arg(table, arg, Row::Now);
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

    fn computed(
        &mut self,
        table: usize,
        node: u32,
        kernel: Kernel,
        row: u32,
        place: Option<(u32, u32)>,
    ) -> Result<Limbs, Error> {
        match self.runs(node, place) {
            true => self.evaluate(table, node, kernel),
            false => Ok(self.carried(table, node, row)),
        }
    }

    fn divide(
        &self,
        table: usize,
        node: u32,
        remainder: bool,
        row: u32,
        place: Option<(u32, u32)>,
    ) -> Result<Limbs, Error> {
        let plan = self.plan;
        let data = plan.nodes[node as usize];

        let &[x, y] = &plan.args[range(data.args)] else {
            return Err(Error::Miscount);
        };

        if !self.runs(node, place) {
            return Ok(self.carried(table, node, row));
        }

        let (x, y) = (self.arg(table, x, Row::Now), self.arg(table, y, Row::Now));
        let (quotient, rest) = divide::words(data.width, x[0] as u64, y[0] as u64);

        let value = match remainder {
            true => rest,
            false => quotient,
        };

        Ok([u128::from(value), 0])
    }

    fn entry(&mut self, table: usize, node: u32, kernel: Kernel, row: u32) -> Result<Limbs, Error> {
        let plan = self.plan;
        let data = plan.nodes[node as usize];
        let places = &plan.places[range(plan.tables[table].places)];

        let mut result = self.evaluate(table, node, kernel)?;

        let tape = &mut self.tapes[table];

        if kernel.zeroed() && !plan.on(data.check, row) {
            tape.cells.fill([0, 0]);

            result = [0, 0];
        }

        let cells = data.cells;

        let mut bit = cells.bits.0;
        for (group, &value) in kernel.cells().zip(tape.cells.iter()) {
            match (group, cells.field) {
                (Cell::Bits(count), _) if cells.bits.1 > 0 => {
                    for k in 0..u32::from(count) {
                        put(
                            &mut tape.row,
                            places[bit as usize],
                            field::bits(value, k, 1),
                        );

                        bit += 1;
                    }
                }
                (Cell::Field(tower), Some(field)) => {
                    for limb in 0..tower.limbs() {
                        let place = places[(field + limb) as usize];
                        put(&mut tape.row, place, value[limb as usize]);
                    }
                }
                _ => {}
            }
        }

        Ok(result)
    }

    fn evaluate(&mut self, table: usize, node: u32, kernel: Kernel) -> Result<Limbs, Error> {
        let plan = self.plan;
        let data = plan.nodes[node as usize];
        let first = plan.tables[table].nodes.0;

        let tape = &mut self.tapes[table];

        tape.operands.clear();

        for &arg in &plan.args[range(data.args)] {
            let operand = match arg {
                Arg::Node(at) => Operand {
                    value: tape.now[(at - first) as usize],
                    width: plan.nodes[at as usize].width,
                    field: plan.nodes[at as usize].field,
                },
                Arg::Const(at) => {
                    let constant = plan.consts[at as usize];

                    Operand {
                        value: constant.value,
                        width: constant.width,
                        field: constant.field,
                    }
                }
            };

            tape.operands.push(operand);
        }

        tape.cells.clear();
        tape.cells.resize(kernel.cells().count(), [0, 0]);

        kernel
            .fill(&tape.operands, &mut tape.cells)
            .ok_or(Error::Narrowing)
    }

    fn runs(&self, node: u32, place: Option<(u32, u32)>) -> bool {
        place
            .and_then(|(_, offset)| self.iteration_of(node, offset))
            .is_some()
    }

    fn iteration_of(&self, node: u32, offset: u32) -> Option<u32> {
        let plan = self.plan;
        let data = plan.nodes[node as usize];

        let Some(scope) = data.scope else {
            return (offset == data.row).then_some(0);
        };

        let iteration = plan.iteration(scope, offset)?;

        (offset == plan.start(scope, iteration) + data.row).then_some(iteration)
    }

    fn arg(&self, table: usize, arg: Arg, row: Row) -> Limbs {
        let plan = self.plan;
        match arg {
            Arg::Node(node) => {
                let tape = &self.tapes[table];
                let local = (node - plan.tables[table].nodes.0) as usize;

                match row {
                    Row::Now => tape.now[local],
                    Row::Before => tape.before[local],
                }
            }
            Arg::Const(at) => plan.consts[at as usize].value,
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

    let mut tapes = Vec::with_capacity(plan.tables.len());
    for at in 0..plan.tables.len() {
        let own = match at {
            0 => mem::take(&mut inputs),
            _ => Zeroizing::new(Vec::with_capacity(plan.inputs(at))),
        };

        tapes.push(Tape::new(plan, at, own)?);
    }

    let mut order: Vec<u32> = (0..plan.slots.len() as u32).collect();

    order.sort_by_key(|&slot| plan.slots[slot as usize].1);

    let mut filler = Filler {
        plan,
        natives,
        tapes,
        publics: vec![0; plan.slots.len()],
        order,
        next: 0,
    };

    let mut results: Zeroizing<Vec<Limbs>> = Zeroizing::default();

    filler.block(0, 0, &mut results)?;

    for table in 0..plan.tables.len() {
        if plan.tables[table].native.is_none() {
            filler.padding(table)?;
        }
    }

    let rows = main.rows as usize;
    let publics = filler.publics.iter().map(|&value| F::from(value)).collect();

    let mut answers = Vec::with_capacity(plan.tables.len());
    let mut traces = Vec::with_capacity(plan.tables.len());

    for (table, tape) in filler.tapes.into_iter().enumerate() {
        answers.push(answered(plan, natives, table, &tape)?);
        traces.push(tape.builder.map(TraceBuilder::build));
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

fn write(row: &mut [u128], places: &[Place], columns: Columns, flat: Option<Tower>, value: Limbs) {
    let word = columns.word.map(|word| places[word as usize]);
    let (first, count) = columns.bits;

    let coordinates = match flat {
        Some(tower) if count > 0 || !matches!(word, None | Some(Place::Flat(_))) => {
            field::coordinates(tower, value)
        }
        _ => value,
    };

    if let Some(word) = columns.word {
        for limb in 0..flat.map_or(1, Tower::limbs) {
            let place = places[(word + limb) as usize];
            let held = match place {
                Place::Flat(_) => value[limb as usize],
                _ => coordinates[limb as usize],
            };

            put(row, place, held);
        }
    }

    for k in 0..count {
        put(
            row,
            places[(first + k) as usize],
            field::bits(coordinates, k, 1),
        );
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

fn put(row: &mut [u128], place: Place, value: u128) {
    match place {
        Place::Whole(column) | Place::Flat(column) => row[column as usize] |= value,
        Place::Bit(column, bit) => row[column as usize] |= (value & 1) << bit,
    }
}

fn read(row: &[u128], types: &[ColumnType], place: Place) -> u128 {
    match place {
        Place::Whole(column) => row[column as usize],
        Place::Flat(column) => {
            let column = column as usize;

            field::coordinates(tower(types[column]), [row[column], 0])[0]
        }
        Place::Bit(column, bit) => (row[column as usize] >> bit) & 1,
    }
}

fn flush(
    builder: &mut TraceBuilder,
    types: &[ColumnType],
    flat: &[bool],
    row: &[u128],
    at: u32,
) -> Result<(), Error> {
    let at = at as usize;
    for (column, ((&ty, &flat), &value)) in types.iter().zip(flat).zip(row).enumerate() {
        let written = match (ty, flat) {
            (ColumnType::Bit, _) => builder.set_bit(column, at, Bit::new(value as u8)),
            (ColumnType::B8, false) => builder.set_b8(column, at, Block8::from(value as u8)),
            (ColumnType::B8, true) => {
                builder.set_b8_flat(column, at, Flat::from_raw(Block8::from(value as u8)))
            }
            (ColumnType::B16, false) => builder.set_b16(column, at, Block16::from(value as u16)),
            (ColumnType::B16, true) => {
                builder.set_b16_flat(column, at, Flat::from_raw(Block16::from(value as u16)))
            }
            (ColumnType::B32, false) => builder.set_b32(column, at, Block32::from(value as u32)),
            (ColumnType::B32, true) => {
                builder.set_b32_flat(column, at, Flat::from_raw(Block32::from(value as u32)))
            }
            (ColumnType::B64, false) => builder.set_b64(column, at, Block64::from(value as u64)),
            (ColumnType::B64, true) => {
                builder.set_b64_flat(column, at, Flat::from_raw(Block64::from(value as u64)))
            }
            (ColumnType::B128, false) => builder.set_b128(column, at, Block128::from(value)),
            (ColumnType::B128, true) => {
                builder.set_b128_flat(column, at, Flat::from_raw(Block128::from(value)))
            }
        };

        written.map_err(|_| Error::Trace)?;
    }

    Ok(())
}

fn tower(ty: ColumnType) -> Tower {
    match ty {
        ColumnType::Bit | ColumnType::B8 => Tower::B8,
        ColumnType::B16 => Tower::B16,
        ColumnType::B32 => Tower::B32,
        ColumnType::B64 => Tower::B64,
        ColumnType::B128 => Tower::B128,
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
