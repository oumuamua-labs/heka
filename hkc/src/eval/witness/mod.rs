// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::mem;

use hekate_core::trace::{ColumnType, TraceBuilder};
use hekate_math::{Bit, Block8, Block16, Block32, Block64, Block128, TowerField};
use hekate_program::{ProgramInstance, ProgramWitness};
use zeroize::{Zeroize, Zeroizing};

use super::Interpreter;
use super::assembly::rows::marks;
use super::assembly::{Assembly, Columns, Place};
use super::check::Protocol;
use super::fault::{Error, Fault, Result, Tag};
use super::prim::{Cell, Entry, Operand, divide};
use super::stage::{Constant, Rows, Staged, range};
use super::term::{Arg, Op, Scalar, SeedKind};
use super::types;
use super::value::{Field, Repr, Value, Word};

struct Tape {
    builder: Option<TraceBuilder>,
    row: Zeroizing<Vec<u128>>,
    now: Zeroizing<Vec<u128>>,
    before: Zeroizing<Vec<u128>>,
    cells: Zeroizing<Vec<u128>>,
    operands: Zeroizing<Vec<Operand>>,
    inputs: Zeroizing<Vec<u128>>,
    fired: Vec<u32>,
    ready: Vec<u32>,
    returns: Vec<Zeroizing<Vec<u128>>>,
}

impl Tape {
    fn new(assembly: &Assembly, at: usize, inputs: Zeroizing<Vec<u128>>) -> Result<Self> {
        let layout = assembly.layout();
        let schedule = layout.schedule();
        let staged = schedule.staged();
        let table = staged.tables()[at];
        let height = assembly.grid(at).height.height;
        let types = assembly.types(at);

        let builder = match height {
            0 => None,
            _ => {
                let vars = height.trailing_zeros() as usize;

                Some(TraceBuilder::new_secret(types, vars).map_err(|_| Fault::TableRows)?)
            }
        };

        let ready = staged.args()[range(table.results)]
            .iter()
            .map(|&arg| match arg {
                Arg::Term(term) => schedule.ready(term.index() as u32),
                Arg::Const(_) => 0,
            })
            .collect();

        // A refill past capacity frees the old buffer unwiped.
        let (cells, operands) = range(table.nodes)
            .filter_map(|node| layout.entry(node as u32).or(layout.computed(node as u32)))
            .fold((0, 0), |(cells, operands), entry| {
                (
                    cells.max(entry.cells().count()),
                    operands.max(entry.operands()),
                )
            });

        Ok(Self {
            builder,
            row: Zeroizing::new(vec![0; types.len()]),
            now: Zeroizing::new(vec![0; table.nodes.1 as usize]),
            before: Zeroizing::new(vec![0; table.nodes.1 as usize]),
            cells: Zeroizing::new(Vec::with_capacity(cells)),
            operands: Zeroizing::new(Vec::with_capacity(operands)),
            inputs,
            fired: vec![0; table.calls.1 as usize],
            ready,
            returns: vec![Zeroizing::default(); table.calls.1 as usize],
        })
    }
}

#[derive(Clone, Copy)]
enum Row {
    Now,
    Before,
}

struct Filler<'f> {
    assembly: &'f Assembly,
    tapes: Vec<Tape>,
    publics: Vec<u128>,
    order: Vec<u32>,
    next: usize,
}

impl Filler<'_> {
    fn block(&mut self, table: usize, block: u32, results: &mut Vec<u128>) -> Result<()> {
        let assembly = self.assembly;
        let staged = assembly.layout().schedule().staged();
        let leaves = &staged.args()[range(staged.tables()[table].results)];
        let rows = assembly.grid(table).height.block;

        self.tapes[table].fired.fill(0);

        results.zeroize();
        results.resize(leaves.len(), 0);

        for offset in 0..rows {
            self.row(table, block * rows + offset, Some((block, offset)))?;

            for (at, &leaf) in leaves.iter().enumerate() {
                if self.tapes[table].ready[at] == offset {
                    results[at] = self.arg(table, leaf, Row::Now);
                }
            }
        }

        Ok(())
    }

    fn padding(&mut self, table: usize) -> Result<()> {
        let height = self.assembly.grid(table).height;
        for row in height.block * height.blocks..height.height {
            self.row(table, row, None)?;
        }

        Ok(())
    }

    fn row(&mut self, table: usize, row: u32, place: Option<(u32, u32)>) -> Result<()> {
        let assembly = self.assembly;
        let layout = assembly.layout();
        let staged = layout.schedule().staged();
        let data = staged.tables()[table];

        let tape = &mut self.tapes[table];

        mem::swap(&mut tape.now, &mut tape.before);
        tape.row.fill(0);

        let mut input = 0;
        for node in range(data.nodes).map(|node| node as u32) {
            let value = match staged.nodes()[node as usize].op {
                Op::Input => {
                    let inputs = &self.tapes[table].inputs;
                    let leaf = match place {
                        Some(_) => inputs.get(input).copied().ok_or(Fault::Miscount("call"))?,
                        None => 0,
                    };

                    input += 1;

                    match layout.commits(node) {
                        true => self.free(table, node, row, place, leaf),
                        false => leaf,
                    }
                }
                _ => self.value(table, node, row, place)?,
            };

            let tape = &mut self.tapes[table];

            tape.now[(node - data.nodes.0) as usize] = value;

            if layout.commits(node) {
                write(
                    &mut tape.row,
                    assembly.places(table),
                    assembly.values(node),
                    value,
                );
            }
        }

        if let Some((block, offset)) = place {
            self.calls(table, block, offset)?;
        }

        let places = assembly.places(table);
        let tape = &mut self.tapes[table];

        assembly.pinned(table, row, &mut |column, value| {
            put(&mut tape.row, places[column as usize], value);
        });

        if let Some(builder) = &mut tape.builder {
            flush(builder, assembly.types(table), &tape.row, row)?;
        }

        if table == 0 {
            let slots = assembly.slots(0);
            while let Some(&slot) = self.order.get(self.next)
                && slots[slot as usize].1 == row
            {
                let (column, _) = slots[slot as usize];

                self.publics[slot as usize] = read(&tape.row, places[column as usize]);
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
    ) -> Result<u128> {
        let assembly = self.assembly;
        let layout = assembly.layout();
        let staged = layout.schedule().staged();
        let data = staged.nodes()[node as usize];
        let args = &staged.args()[range(data.args)];

        let value = match data.op {
            Op::Column(column) => assembly.fixed(table, column, row),
            Op::State => self.state(table, node, row, place),
            Op::Hint => {
                let own = self.arg(table, args[0], Row::Now);

                self.free(table, node, row, place, own)
            }
            Op::Stream => {
                let own = self.element(table, node, place);

                self.free(table, node, row, place, own)
            }
            Op::Returned(call) => self.returned(table, node, call, row, place)?,
            Op::Computed(name) => self.computed(table, node, row, place, name)?,
            Op::Prim(_) | Op::Select => match layout.entry(node) {
                Some(entry) if !layout.asserted(node) => {
                    let computed = self.entry(table, node, entry, row);

                    self.defined(table, node, row, computed)
                }
                _ => 0,
            },
            Op::Gather => {
                let [at, elements @ ..] = args else {
                    return Err(Error::from(Fault::Miscount("nth")).at(data.span));
                };

                let index = self.arg(table, *at, Row::Now) as usize;

                let computed = match elements.get(index) {
                    Some(&element) => self.arg(table, element, Row::Now),
                    None => 0,
                };

                self.defined(table, node, row, computed)
            }
            Op::Commit => {
                let computed = self.arg(table, args[0], Row::Now);

                self.defined(table, node, row, computed)
            }
            _ => 0,
        };

        Ok(value)
    }

    fn free(
        &self,
        table: usize,
        node: u32,
        row: u32,
        place: Option<(u32, u32)>,
        own: u128,
    ) -> u128 {
        let layout = self.assembly.layout();
        let staged = layout.schedule().staged();

        if !layout.commits(node) {
            return own;
        }

        let arises = place
            .and_then(|(_, offset)| self.iteration_of(table, node, offset))
            .is_some_and(|iteration| marks(staged, staged.guard(node), iteration));

        match arises {
            true => own,
            false => self.carried(table, node, row),
        }
    }

    fn defined(&self, table: usize, node: u32, row: u32, computed: u128) -> u128 {
        let assembly = self.assembly;
        let layout = assembly.layout();

        if !layout.commits(node) {
            return computed;
        }

        match assembly.on(table, layout.selection().nodes[node as usize].define, row) {
            true => computed,
            false => self.carried(table, node, row),
        }
    }

    fn carried(&self, table: usize, node: u32, row: u32) -> u128 {
        let assembly = self.assembly;
        let copy = assembly.layout().selection().nodes[node as usize].copy;
        let first = assembly.layout().schedule().staged().tables()[table]
            .nodes
            .0;

        match row.checked_sub(1) {
            Some(previous) if assembly.on(table, copy, previous) => {
                self.tapes[table].before[(node - first) as usize]
            }
            _ => 0,
        }
    }

    fn state(&self, table: usize, node: u32, row: u32, place: Option<(u32, u32)>) -> u128 {
        let assembly = self.assembly;
        let layout = assembly.layout();
        let schedule = layout.schedule();
        let staged = schedule.staged();

        let Some(scope) = schedule.scope(node) else {
            return 0;
        };

        let looped = &staged.loops()[scope as usize];
        let states = &staged.states()[range(looped.states)];

        let Some(at) = states.iter().position(|state| state.node == node) else {
            return 0;
        };

        let opening = place
            .and_then(|(_, offset)| self.iteration_of(table, node, offset))
            .is_some_and(|iteration| iteration % (looped.trip + 1) == 0);

        if opening {
            return self.arg(table, states[at].start, Row::Now);
        }

        if let Some(previous) = row.checked_sub(1) {
            let paths = staged.paths()[range(looped.paths)].iter();
            for (offset, path) in paths.enumerate() {
                let gate = layout.selection().paths[looped.paths.0 as usize + offset];

                if assembly.on(table, gate, previous) {
                    let next = staged.args()[range(path.next)][at];
                    return self.arg(table, next, Row::Before);
                }
            }
        }

        self.carried(table, node, row)
    }

    fn element(&self, table: usize, node: u32, place: Option<(u32, u32)>) -> u128 {
        let schedule = self.assembly.layout().schedule();
        let staged = schedule.staged();

        let (Some((_, offset)), Some(scope)) = (place, schedule.scope(node)) else {
            return 0;
        };

        let Some(iteration) = self.iteration_of(table, node, offset) else {
            return 0;
        };

        let trip = staged.loops()[scope as usize].trip;
        let elements = &staged.args()[range(staged.nodes()[node as usize].args)];

        match elements.get((iteration % (trip + 1)) as usize) {
            Some(&element) => self.arg(table, element, Row::Now),
            None => 0,
        }
    }

    fn returned(
        &mut self,
        table: usize,
        node: u32,
        call: u32,
        row: u32,
        place: Option<(u32, u32)>,
    ) -> Result<u128> {
        let assembly = self.assembly;
        let staged = assembly.layout().schedule().staged();
        let site = staged.calls()[call as usize];
        let first = staged.tables()[table].calls.0;

        let fired = |iteration: u32| match site.owner {
            Some(_) => marks(staged, site.selector, iteration),
            None => site.selector != Rows::Never,
        };

        let fires = place
            .and_then(|(_, offset)| self.iteration_of(table, node, offset))
            .is_some_and(fired);

        let port = staged.tables()[site.table as usize].protocol == Protocol::Pair
            && place
                .and_then(|(_, offset)| self.iteration_of(table, node, offset + 1))
                .is_some_and(fired);

        if port {
            let arg = staged.args()[range(site.args)]
                .get((node - site.results.0) as usize)
                .copied()
                .ok_or(Fault::Miscount("call"))?;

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
            .ok_or_else(|| Fault::Miscount("call").into())
    }

    fn calls(&mut self, table: usize, block: u32, offset: u32) -> Result<()> {
        let calls = self.assembly.layout().schedule().staged().tables()[table].calls;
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
    ) -> Result<()> {
        let assembly = self.assembly;
        let schedule = assembly.layout().schedule();
        let staged = schedule.staged();
        let site = staged.calls()[call as usize];
        let local = (call - staged.tables()[table].calls.0) as usize;
        let call_row = schedule.call_row(call);

        let iteration = match site.owner {
            None => (offset == call_row && site.selector != Rows::Never).then_some(0),
            Some(owner) => {
                let grid = assembly.grid(table);

                grid.iteration(owner, offset).filter(|&iteration| {
                    let start = grid.starts(owner)[iteration as usize];

                    offset == start + call_row && marks(staged, site.selector, iteration)
                })
            }
        };

        let returns_here = site.results.1 > 0 && schedule.row(site.results.0) == call_row;

        if iteration.is_none() || returns_here != early {
            return Ok(());
        }

        let target = site.table as usize;
        let mut inputs = mem::take(&mut self.tapes[target].inputs);

        inputs.zeroize();
        inputs.extend(
            staged.args()[range(site.args)]
                .iter()
                .map(|&arg| self.arg(table, arg, Row::Now)),
        );

        self.tapes[target].inputs = inputs;

        let per = staged.marked(site.owner, site.selector) as u32;
        let callee = schedule.first_block(call) + block * per + self.tapes[table].fired[local];

        self.tapes[table].fired[local] += 1;

        let mut results = mem::take(&mut self.tapes[table].returns[local]);

        self.block(target, callee, &mut results)?;

        self.tapes[table].returns[local] = results;

        Ok(())
    }

    fn computed(
        &mut self,
        table: usize,
        node: u32,
        row: u32,
        place: Option<(u32, u32)>,
        name: &'static str,
    ) -> Result<u128> {
        let layout = self.assembly.layout();
        let staged = layout.schedule().staged();
        let data = staged.nodes()[node as usize];

        let runs = place
            .and_then(|(_, offset)| self.iteration_of(table, node, offset))
            .is_some();

        if let Some(entry) = layout.computed(node) {
            return Ok(match runs {
                true => self.evaluate(table, node, entry),
                false => self.carried(table, node, row),
            });
        }

        let &[x, y] = &staged.args()[range(data.args)] else {
            return Err(Error::from(Fault::Miscount(name)).at(data.span));
        };

        let Scalar::Word(width) = data.ty else {
            return Err(Error::from(Fault::Lowering(name)).at(data.span));
        };

        if !runs {
            return Ok(self.carried(table, node, row));
        }

        let (x, y) = (self.arg(table, x, Row::Now), self.arg(table, y, Row::Now));
        let (quotient, remainder) = divide::words(width, x as u64, y as u64);

        match name {
            "quot" => Ok(u128::from(quotient)),
            "rem" | "mod" => Ok(u128::from(remainder)),
            _ => Err(Error::from(Fault::Lowering(name)).at(data.span)),
        }
    }

    fn entry(&mut self, table: usize, node: u32, entry: Entry, row: u32) -> u128 {
        let assembly = self.assembly;
        let layout = assembly.layout();

        let mut result = self.evaluate(table, node, entry);

        let tape = &mut self.tapes[table];
        let check = layout.selection().nodes[node as usize].check;

        if entry.zeroed() && !assembly.on(table, check, row) {
            tape.cells.fill(0);

            result = 0;
        }

        let cells = assembly.cells(node);
        let places = assembly.places(table);

        let mut bit = cells.bits.0;
        for (group, &value) in entry.cells().zip(tape.cells.iter()) {
            match (group, cells.field) {
                (Cell::Bits(count), _) if cells.bits.1 > 0 => {
                    for k in 0..u32::from(count) {
                        put(&mut tape.row, places[bit as usize], (value >> k) & 1);

                        bit += 1;
                    }
                }
                (Cell::Field(_), Some(field)) => put(&mut tape.row, places[field as usize], value),
                _ => {}
            }
        }

        result
    }

    fn evaluate(&mut self, table: usize, node: u32, entry: Entry) -> u128 {
        let staged = self.assembly.layout().schedule().staged();
        let data = staged.nodes()[node as usize];
        let first = staged.tables()[table].nodes.0;

        let tape = &mut self.tapes[table];

        tape.operands.clear();

        let operands = staged.args()[range(data.args)]
            .iter()
            .take(entry.operands());

        for (at, &arg) in operands.enumerate() {
            let operand = match arg {
                Arg::Term(term) => Operand {
                    value: tape.now[term.index() - first as usize],
                    width: width(staged.nodes()[term.index()].ty),
                },
                Arg::Const(index) => {
                    let constant = staged.consts()[index as usize];

                    let width = match constant {
                        Constant::Word(word) => word.width(),
                        Constant::Field(field) => field.tower().bits() as u8,
                        Constant::Int(_) => entry.operand_width(at),
                    };

                    Operand {
                        value: constant.coordinates(),
                        width,
                    }
                }
            };

            tape.operands.push(operand);
        }

        tape.cells.clear();
        tape.cells.resize(entry.cells().count(), 0);

        entry.fill(&tape.operands, &mut tape.cells)
    }

    fn iteration_of(&self, table: usize, node: u32, offset: u32) -> Option<u32> {
        let assembly = self.assembly;
        let schedule = assembly.layout().schedule();
        let row = schedule.row(node);

        let Some(scope) = schedule.scope(node) else {
            return (offset == row).then_some(0);
        };

        let grid = assembly.grid(table);
        let iteration = grid.iteration(scope, offset)?;

        (offset == grid.starts(scope)[iteration as usize] + row).then_some(iteration)
    }

    fn arg(&self, table: usize, arg: Arg, row: Row) -> u128 {
        let staged = self.assembly.layout().schedule().staged();
        match arg {
            Arg::Term(term) => {
                let tape = &self.tapes[table];
                let local = term.index() - staged.tables()[table].nodes.0 as usize;

                match row {
                    Row::Now => tape.now[local],
                    Row::Before => tape.before[local],
                }
            }
            Arg::Const(at) => staged.consts()[at as usize].coordinates(),
        }
    }
}

/// Fills the trace of every table of `assembly` from the circuit's
/// non-static `inputs`, row by row, and gives the instance of its
/// public slots with the witness, the called tables in build order.
pub(super) fn fill<F: TowerField>(
    assembly: &Assembly,
    interp: &mut Interpreter,
    inputs: &[Value],
) -> Result<(ProgramInstance<F>, ProgramWitness<F>)> {
    let staged = assembly.layout().schedule().staged();
    let slots = assembly.slots(0);

    let inputs = coerced(assembly, interp, inputs)?;

    let mut main = leaves(staged, &inputs)?;
    let mut tapes = Vec::with_capacity(staged.tables().len());

    for at in 0..staged.tables().len() {
        let own = match at {
            0 => mem::take(&mut main),
            _ => Zeroizing::default(),
        };

        tapes.push(Tape::new(assembly, at, own)?);
    }

    let mut order: Vec<u32> = (0..slots.len() as u32).collect();

    order.sort_by_key(|&slot| slots[slot as usize].1);

    let mut filler = Filler {
        assembly,
        tapes,
        publics: vec![0; slots.len()],
        order,
        next: 0,
    };

    let mut results: Zeroizing<Vec<u128>> = Zeroizing::default();

    filler.block(0, 0, &mut results)?;

    for table in 0..staged.tables().len() {
        filler.padding(table)?;
    }

    let rows = assembly.grid(0).height.height as usize;
    let publics = filler.publics.iter().map(|&value| F::from(value)).collect();

    let mut traces = filler
        .tapes
        .into_iter()
        .map(|tape| tape.builder.map(TraceBuilder::build));

    let main = traces.next().flatten().ok_or(Fault::NoRows)?;
    let witness = ProgramWitness::new(main).with_chiplets(traces.flatten().collect());

    Ok((ProgramInstance::new(rows, publics), witness))
}

fn coerced(assembly: &Assembly, interp: &mut Interpreter, inputs: &[Value]) -> Result<Vec<Value>> {
    let params = assembly.params();

    if inputs.len() != params.len() {
        return Err(Fault::Arity {
            min: params.len() as u32,
            max: Some(params.len() as u32),
            got: inputs.len() as u32,
        }
        .into());
    }

    interp.meter.restart();

    params
        .iter()
        .zip(inputs)
        .map(|((ty, seed), input)| {
            let secret = seed.kind == SeedKind::Secret;

            types::coerce(interp, ty, input.clone())
                .map_err(|error| error.withheld(secret).at(seed.span))
        })
        .collect()
}

fn leaves(staged: &Staged, inputs: &[Value]) -> Result<Zeroizing<Vec<u128>>> {
    let table = staged.tables()[0];

    let nodes: Vec<_> = staged.nodes()[range(table.nodes)]
        .iter()
        .filter(|node| node.op == Op::Input)
        .collect();

    let mut flat = Vec::new();
    for input in inputs {
        flatten(input, &mut flat);
    }

    if flat.len() != nodes.len() {
        return Err(Fault::Length {
            expected: nodes.len() as u64,
            got: flat.len() as u64,
        }
        .into());
    }

    let mut values = Zeroizing::new(Vec::with_capacity(flat.len()));
    for (leaf, node) in flat.iter().zip(&nodes) {
        let secret = node.seed.kind == SeedKind::Secret;
        let value =
            scalar(leaf, node.ty).map_err(|error| error.withheld(secret).at(node.seed.span))?;

        values.push(value);
    }

    Ok(values)
}

fn flatten<'v>(value: &'v Value, out: &mut Vec<&'v Value>) {
    match &value.0 {
        Repr::Vector(seq) | Repr::List(seq) => {
            for item in seq.items() {
                flatten(item, out);
            }
        }
        Repr::Record(record) => {
            for field in record.fields() {
                flatten(field, out);
            }
        }
        _ => out.push(value),
    }
}

fn scalar(leaf: &Value, ty: Scalar) -> Result<u128> {
    let expected = match ty {
        Scalar::Word(width) => Tag::Word(width),
        Scalar::Field(tower) => Tag::Field(tower),
        Scalar::Int(_) => Tag::Int,
    };

    let fits = |value| {
        Error::from(Fault::DoesNotFit {
            value,
            into: expected,
        })
    };

    match (&leaf.0, ty) {
        (Repr::Word(word), Scalar::Word(width)) if word.width() == width => {
            Ok(u128::from(word.bits()))
        }
        (Repr::Field(field), Scalar::Field(tower)) if field.tower() == tower => {
            Ok(field.coordinates())
        }
        (Repr::Int(int), Scalar::Word(width)) => Word::from_static(width, *int)
            .map(|word| u128::from(word.bits()))
            .ok_or_else(|| fits(*int)),
        (Repr::Int(int), Scalar::Field(tower)) => Field::from_static(tower, *int)
            .map(Field::coordinates)
            .ok_or_else(|| fits(*int)),
        _ => Err(Fault::Mismatch {
            expected,
            got: Tag::of(leaf),
        }
        .into()),
    }
}

fn write(row: &mut [u128], places: &[Place], columns: Columns, value: u128) {
    if let Some(word) = columns.word {
        put(row, places[word as usize], value);
    }

    let (first, count) = columns.bits;
    for k in 0..count {
        put(row, places[(first + k) as usize], (value >> k) & 1);
    }
}

fn put(row: &mut [u128], place: Place, value: u128) {
    match place {
        Place::Whole(column) => row[column as usize] |= value,
        Place::Bit(column, bit) => row[column as usize] |= (value & 1) << bit,
    }
}

fn read(row: &[u128], place: Place) -> u128 {
    match place {
        Place::Whole(column) => row[column as usize],
        Place::Bit(column, bit) => (row[column as usize] >> bit) & 1,
    }
}

fn flush(builder: &mut TraceBuilder, types: &[ColumnType], row: &[u128], at: u32) -> Result<()> {
    let at = at as usize;
    for (column, (&ty, &value)) in types.iter().zip(row).enumerate() {
        let written = match ty {
            ColumnType::Bit => builder.set_bit(column, at, Bit::new(value as u8)),
            ColumnType::B8 => builder.set_b8(column, at, Block8::from(value as u8)),
            ColumnType::B16 => builder.set_b16(column, at, Block16::from(value as u16)),
            ColumnType::B32 => builder.set_b32(column, at, Block32::from(value as u32)),
            ColumnType::B64 => builder.set_b64(column, at, Block64::from(value as u64)),
            ColumnType::B128 => builder.set_b128(column, at, Block128::from(value)),
        };

        written.map_err(|_| Fault::Trace)?;
    }

    Ok(())
}

fn width(ty: Scalar) -> u8 {
    match ty {
        Scalar::Word(width) => width,
        Scalar::Field(tower) => tower.bits() as u8,
        Scalar::Int(_) => 0,
    }
}
