// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::collections::HashMap;

use heka_rt::field::{Limbs, Tower};
use heka_rt::fill;
use heka_rt::plan::{self, Plan, Values};
use heka_rt::shape::{Pack, Settled, Shape, Store, range};
use hekate_math::TowerField;
use hekate_program::{ProgramInstance, ProgramWitness};
use zeroize::Zeroizing;

use crate::eval::Interpreter;
use crate::eval::check::Protocol;
use crate::eval::fault::{Error, Fault, Result, Tag};
use crate::eval::layout;
use crate::eval::layout::fault::LayoutFault;
use crate::eval::prim::Entry;
use crate::eval::stage::{self, Constant, Staged};
use crate::eval::term::{self, Op, Scalar, SeedKind};
use crate::eval::types;
use crate::eval::value::{Field, Repr, Value, Word};

use super::{Assembly, ordinal, since};

/// Plan of one table in the making, whose indices
/// count from the first of each kind the table holds.
struct Lowering<'a> {
    assembly: &'a Assembly,
    table: usize,
    data: stage::Table,

    /// Place of each staged fixed column among those of
    /// the table, `u32::MAX` for those of the others.
    local: Vec<u32>,

    /// Gate of the rows on which each stream of the main table
    /// is bound to the other reader of its slot, by stream.
    bound: Vec<(u32, plan::Gate)>,

    known: HashMap<(Limbs, u16, Option<Tower>), u32>,
    plan: plan::Table,
}

impl Lowering<'_> {
    fn series(&mut self) {
        let layout = &self.assembly.layout;
        let staged = layout.schedule().staged();
        let loops = range(self.data.loops);

        for (at, column) in staged.columns().iter().enumerate() {
            if !loops.contains(&(column.owner as usize)) {
                continue;
            }

            let pack = column.ty.pack();
            let shape = copied(column.shape(), pack, staged.stores(), &mut self.plan.staged);

            self.local[at] = self.plan.series.len() as u32;

            self.plan.series.push(plan::Series {
                owner: column.owner - self.data.loops.0,
                pack,
                shape,
                rides: layout.rides(at as u32),
            });
        }
    }

    fn binds(&mut self) {
        let layout = &self.assembly.layout;
        let staged = layout.schedule().staged();
        let selection = layout.selection();

        if self.table > 0 {
            return;
        }

        self.bound = selection
            .binds
            .iter()
            .zip(&selection.bound)
            .filter(|(bind, _)| bind.table == 0 && staged.strided(bind.node).is_some())
            .map(|(bind, &selector)| (bind.node, self.gate(layout::Gate::Bit(selector))))
            .collect();

        self.bound.sort_by_key(|&(stream, _)| stream);

        self.plan.binds = self.bound.iter().map(|&(_, gate)| gate).collect();
    }

    fn node(&mut self, node: u32) -> Result<()> {
        let assembly = self.assembly;
        let layout = &assembly.layout;
        let schedule = layout.schedule();
        let staged = schedule.staged();
        let data = staged.nodes()[node as usize];
        let args = &staged.args()[range(data.args)];
        let field = field_of(data.ty);

        let (op, args) = match data.op {
            Op::Input(slot) => (plan::Op::Input(slot), (0, 0)),
            Op::Column(column) => (plan::Op::Fixed(self.local[column as usize]), (0, 0)),
            Op::State => (self.state(node), (0, 0)),
            Op::Hint => (plan::Op::Hint, self.args(args, |_| field, None)?),
            Op::Stream => match staged.strided(node) {
                Some(tape) => {
                    let from = self.bound.partition_point(|&(stream, _)| stream < node);
                    let to = self.bound.partition_point(|&(stream, _)| stream <= node);

                    self.plan.strided.push(plan::Strided {
                        first: tape.first,
                        base: tape.base,
                        stride: tape.stride,
                        count: tape.count,
                        binds: since(from, to),
                    });

                    let at = self.plan.strided.len() as u32 - 1;

                    (plan::Op::Tape(at), (0, 0))
                }
                None => (plan::Op::Stream, self.args(args, |_| field, None)?),
            },
            Op::Returned(call) => (plan::Op::Returned(call - self.data.calls.0), (0, 0)),
            Op::Prim(_) | Op::Select => match layout.entry(node) {
                Some(entry) if !layout.asserted(node) => {
                    (plan::Op::Entry(entry.kernel()), self.operands(args, entry)?)
                }
                _ => (plan::Op::Zero, (0, 0)),
            },
            Op::Gather if args.is_empty() => {
                return Err(Error::from(LayoutFault::Miscount("nth")).at(data.span));
            }
            Op::Gather => (
                plan::Op::Gather,
                self.args(args, |at| field.filter(|_| at > 0), None)?,
            ),
            Op::Commit => (plan::Op::Commit, self.args(args, |_| field, None)?),
            Op::Placeholder | Op::Recurred => (plan::Op::Zero, (0, 0)),
        };

        let gates = layout.selection().nodes[node as usize];

        self.plan.nodes.push(plan::Node {
            op,
            args,
            width: width(data.ty),
            field,
            row: schedule.row(node),
            scope: self.scope(schedule.scope(node)),
            guard: self.rows(staged.guard(node)),
            commits: layout.commits(node),
            values: assembly.placed.values[node as usize],
            cells: assembly.placed.cells[node as usize],
            define: self.gate(gates.define),
            copy: self.gate(gates.copy),
            check: self.gate(gates.check),
        });

        Ok(())
    }

    fn results(&mut self) -> Result<()> {
        let schedule = self.assembly.layout.schedule();
        let staged = schedule.staged();

        let returned = staged
            .calls()
            .iter()
            .find(|call| call.table as usize == self.table)
            .map(|call| call.results.0 as usize);

        for (offset, &arg) in staged.args()[range(self.data.results)].iter().enumerate() {
            let ready = match arg {
                term::Arg::Term(term) => schedule.ready(term.index() as u32),
                term::Arg::Const(_) => 0,
            };

            let field = returned.and_then(|node| field_of(staged.nodes()[node + offset].ty));
            let arg = self.arg(arg, field, None)?;

            self.plan.results.push(plan::Leaf { arg, ready });
        }

        Ok(())
    }

    fn loops(&mut self) -> Result<()> {
        let assembly = self.assembly;
        let layout = &assembly.layout;
        let schedule = layout.schedule();
        let staged = schedule.staged();
        let grid = &assembly.sheets[self.table].grid;
        let (offsets, clocks) = layout.clocks();

        for looped in range(self.data.loops) {
            let data = &staged.loops()[looped];
            let carried = &staged.states()[range(data.states)];
            let origins = grid.starts(looped as u32);

            let field = |at: usize| field_of(staged.nodes()[carried[at].node as usize].ty);

            let (origin, state) = (self.plan.origins.len(), self.plan.states.len());
            let (path, clock) = (self.plan.paths.len(), self.plan.clocks.len());

            self.plan
                .origins
                .extend(origins.iter().step_by(data.trip as usize + 1));

            for (at, state) in carried.iter().enumerate() {
                let start = self.arg(state.start, field(at), None)?;
                self.plan.states.push(plan::State { start });
            }

            for at in range(data.paths) {
                let next = &staged.args()[range(staged.paths()[at].next)];
                let next = self.args(next, field, None)?;
                let gate = self.gate(layout.selection().paths[at]);

                self.plan.paths.push(plan::Path { next, gate });
            }

            self.plan
                .clocks
                .extend_from_slice(&offsets[range(clocks[looped])]);

            self.plan.loops.push(plan::Loop {
                trip: data.trip,
                block: schedule.block(looped as u32),
                origins: since(origin, self.plan.origins.len()),
                states: since(state, self.plan.states.len()),
                paths: since(path, self.plan.paths.len()),
                clock: since(clock, self.plan.clocks.len()),
            });
        }

        Ok(())
    }

    fn calls(&mut self) -> Result<()> {
        let schedule = self.assembly.layout.schedule();
        let staged = schedule.staged();

        for at in range(self.data.calls) {
            let call = &staged.calls()[at];
            let callee = &staged.tables()[call.table as usize];
            let row = schedule.call_row(at as u32);

            let fields: Vec<Option<Tower>> = staged.nodes()[range(callee.nodes)]
                .iter()
                .filter(|node| matches!(node.op, Op::Input(_)))
                .map(|node| field_of(node.ty))
                .collect();

            let args = self.args(
                &staged.args()[range(call.args)],
                |at| fields.get(at).copied().flatten(),
                None,
            )?;

            let (results, early) = match call.results {
                (_, 0) => ((0, 0), false),
                (first, count) => (
                    (first - self.data.nodes.0, count),
                    schedule.row(first) == row,
                ),
            };

            self.plan.calls.push(plan::Call {
                owner: self.scope(call.owner),
                selector: self.rows(call.selector),
                pair: callee.protocol == Protocol::Pair,
                args,
                results,
                row,
                per: staged.marked(call.owner, call.selector) as u32,
                early,
            });
        }

        Ok(())
    }

    fn operands(&mut self, args: &[term::Arg], entry: Entry) -> Result<(u32, u32)> {
        let field = field_of(entry.int());
        let count = entry.operands().min(args.len());

        self.args(&args[..count], |_| field, Some(entry))
    }

    fn args(
        &mut self,
        args: &[term::Arg],
        field: impl Fn(usize) -> Option<Tower>,
        entry: Option<Entry>,
    ) -> Result<(u32, u32)> {
        let start = self.plan.args.len();

        for (at, &arg) in args.iter().enumerate() {
            let lowered = self.arg(arg, field(at), entry.map(|entry| (entry, at)))?;
            self.plan.args.push(lowered);
        }

        Ok(since(start, self.plan.args.len()))
    }

    fn arg(
        &mut self,
        arg: term::Arg,
        field: Option<Tower>,
        operand: Option<(Entry, usize)>,
    ) -> Result<plan::Arg> {
        let staged = self.assembly.layout.schedule().staged();
        let width = || operand.map_or(0, |(entry, at)| entry.operand_width(at));

        let index = match arg {
            term::Arg::Term(term) => {
                return Ok(plan::Arg::Node(term.index() as u32 - self.data.nodes.0));
            }
            term::Arg::Const(index) => index,
        };

        let constant = match (staged.consts()[index as usize], field) {
            (Constant::Word(word), _) => plan::Const {
                value: [u128::from(word.bits()), 0],
                width: u16::from(word.width()),
                field: None,
            },
            (Constant::Field(value), _) => plan::Const {
                value: value.flat(),
                width: value.tower().bits() as u16,
                field: Some(value.tower()),
            },
            (Constant::Int(int), Some(tower)) => {
                let value = Field::from_static(tower, int).ok_or(Fault::DoesNotFit {
                    value: int,
                    into: Tag::Field(tower),
                })?;

                plan::Const {
                    value: value.flat(),
                    width: width(),
                    field: Some(tower),
                }
            }
            (Constant::Int(int), None) => plan::Const {
                value: [int.magnitude(), 0],
                width: width(),
                field: None,
            },
        };

        Ok(plan::Arg::Const(self.constant(constant)))
    }

    fn constant(&mut self, constant: plan::Const) -> u32 {
        let key = (constant.value, constant.width, constant.field);

        *self.known.entry(key).or_insert_with(|| {
            self.plan.consts.push(constant);

            self.plan.consts.len() as u32 - 1
        })
    }

    fn state(&self, node: u32) -> plan::Op {
        let schedule = self.assembly.layout.schedule();
        let staged = schedule.staged();

        let Some(scope) = schedule.scope(node) else {
            return plan::Op::Zero;
        };

        let looped = &staged.loops()[scope as usize];
        let states = &staged.states()[range(looped.states)];

        match states.iter().position(|state| state.node == node) {
            Some(at) => plan::Op::State(at as u32),
            None => plan::Op::Zero,
        }
    }

    fn scope(&self, looped: Option<u32>) -> Option<u32> {
        looped.map(|looped| looped - self.data.loops.0)
    }

    fn rows(&self, rows: stage::Rows) -> plan::Rows {
        match rows {
            stage::Rows::Every => plan::Rows::Every,
            stage::Rows::Marked(column) => plan::Rows::Marked(self.local[column as usize]),
            stage::Rows::Never => plan::Rows::Never,
        }
    }

    fn gate(&self, gate: layout::Gate) -> plan::Gate {
        match gate {
            layout::Gate::Always => plan::Gate::Always,
            layout::Gate::Never => plan::Gate::Never,
            layout::Gate::Bit(selector) => {
                // `fix` pins the selectors of a table first, in this order
                let (first, _) = self.assembly.layout.selection().tables[self.table];

                plan::Gate::Pin(selector - first)
            }
        }
    }
}

/// Fills every table's trace from the circuit's non-static `inputs`,
/// as `run` takes them, through the plan the instance's files hold.
pub(super) fn witness<F: TowerField>(
    assembly: &Assembly,
    interp: &mut Interpreter,
    inputs: &[Value],
) -> Result<(ProgramInstance<F>, ProgramWitness<F>)> {
    let inputs = coerced(assembly, interp, inputs)?;
    let leaves = leaves(assembly.staged(), &inputs)?;
    let hooks: Vec<fill::Native> = assembly.linked().map(|linked| linked.hooks).collect();

    let filled = assembly
        .files
        .lend(Plan::read)
        .map_err(fill::Error::from)
        .and_then(|plan| fill::witness(&plan, leaves, &hooks));

    Ok(filled.map_err(Fault::from)?)
}

/// Lowers `table` of the staged graph to the plan its file holds.
pub(super) fn lower(assembly: &Assembly, table: usize) -> Result<plan::Table> {
    let staged = assembly.staged();
    let sheet = &assembly.sheets[table];
    let data = staged.tables()[table];

    let mut lowering = Lowering {
        assembly,
        table,
        data,
        local: vec![u32::MAX; staged.columns().len()],
        bound: Vec::new(),
        known: HashMap::new(),
        plan: plan::Table {
            block: sheet.grid.height.block,
            places: assembly.placed.places[range(sheet.places)].to_vec(),
            types: assembly.placed.types[range(sheet.types)].to_vec(),
            ..plan::Table::default()
        },
    };

    lowering.series();
    lowering.binds();

    for node in range(data.nodes) {
        lowering.node(node as u32)?;
    }

    lowering.results()?;
    lowering.loops()?;
    lowering.calls()?;

    Ok(lowering.plan)
}

/// Gives the seat of `table`, the part of its plan that this instance settles.
pub(super) fn seat(assembly: &Assembly, table: usize) -> plan::Seat {
    let schedule = assembly.layout.schedule();
    let staged = schedule.staged();
    let sheet = &assembly.sheets[table];
    let height = sheet.grid.height;

    let Values { store, runs, rows } = &assembly.pins.values;

    let mut pinned = Values::default();
    let mut pins = Vec::with_capacity(sheet.pins.1 as usize);

    for pin in &assembly.pins.shapes[range(sheet.pins)] {
        let mut pin = pin.plain();

        if let Settled::Shaped(shape) = pin.shape {
            let shape = copied(shape, pin.pack, (store, runs, rows), &mut pinned);
            pin.shape = Settled::Shaped(shape);
        }

        pins.push(pin);
    }

    let calls = range(staged.tables()[table].calls)
        .map(|at| (staged.calls()[at].table, schedule.first_block(at as u32)))
        .collect();

    plan::Seat {
        rows: height.height,
        blocks: height.blocks,
        host: schedule.host(table),
        native: ordinal(staged, table),
        calls,
        pins,
        pinned,
    }
}

pub(super) fn coerced(
    assembly: &Assembly,
    interp: &mut Interpreter,
    inputs: &[Value],
) -> Result<Vec<Value>> {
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

    let mut slots = Vec::new();
    for at in range(table.nodes) {
        let node = &staged.nodes()[at];
        match (node.op, staged.strided(at as u32)) {
            (Op::Input(slot), _) => slots.push((i64::from(slot), node)),
            (Op::Stream, Some(tape)) => slots.extend((0..tape.count).map(|step| {
                let slot = i64::from(tape.base) + i64::from(tape.stride) * i64::from(step);

                (slot, node)
            })),
            _ => {}
        }
    }

    slots.sort_unstable_by_key(|&(slot, _)| slot);
    slots.dedup_by_key(|&mut (slot, _)| slot);

    let mut flat = Vec::new();
    for input in inputs {
        input.leaves(&mut flat);
    }

    if flat.len() != slots.len() {
        return Err(Fault::Length {
            expected: slots.len() as u64,
            got: flat.len() as u64,
        }
        .into());
    }

    let limbs = slots
        .iter()
        .map(|&(_, node)| node.ty.limbs() as usize)
        .sum();

    let mut values = Zeroizing::new(Vec::with_capacity(limbs));
    for (leaf, &(slot, node)) in flat.iter().zip(&slots) {
        if slot != values.len() as i64 {
            return Err(Fault::Form("stage", "one input or tape slot per leaf").into());
        }

        let secret = node.seed.kind == SeedKind::Secret;
        let value =
            scalar(leaf, node.ty).map_err(|error| error.withheld(secret).at(node.seed.span))?;

        values.extend_from_slice(&value[..node.ty.limbs() as usize]);
    }

    Ok(values)
}

fn scalar(leaf: &Value, ty: Scalar) -> Result<Limbs> {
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
            Ok([u128::from(word.bits()), 0])
        }
        (Repr::Field(field), Scalar::Field(tower)) if field.tower() == tower => Ok(field.flat()),
        (Repr::Int(int), Scalar::Word(width)) => Word::from_static(width, *int)
            .map(|word| [u128::from(word.bits()), 0])
            .ok_or_else(|| fits(*int)),
        (Repr::Int(int), Scalar::Field(tower)) => Field::from_static(tower, *int)
            .map(|field| field.flat())
            .ok_or_else(|| fits(*int)),
        _ => Err(Fault::Mismatch {
            expected,
            got: Tag::of(leaf),
        }
        .into()),
    }
}

fn copied(
    shape: Shape,
    pack: Pack,
    (store, runs, rows): (&Store, &[(u32, u32)], &[u32]),
    to: &mut Values,
) -> Shape {
    let (run, row) = (to.runs.len(), to.rows.len());

    let mut values = |(first, count): (u32, u32)| {
        let start = to.store.len(pack);
        for at in first..first + count {
            to.store.push(pack, store.get(pack, at));
        }

        (start, count)
    };

    match shape {
        Shape::Cadence {
            stride,
            count,
            origin,
            values: held,
        } => Shape::Cadence {
            stride,
            count,
            origin,
            values: values(held),
        },
        Shape::Segments {
            runs: at,
            values: held,
        } => {
            let values = values(held);

            to.runs.extend_from_slice(&runs[range(at)]);

            Shape::Segments {
                runs: since(run, to.runs.len()),
                values,
            }
        }
        Shape::Sparse {
            rows: at,
            values: held,
        } => {
            let values = values(held);

            to.rows.extend_from_slice(&rows[range(at)]);

            Shape::Sparse {
                rows: since(row, to.rows.len()),
                values,
            }
        }
        Shape::Dense(held) => Shape::Dense(values(held)),
    }
}

fn width(ty: Scalar) -> u16 {
    match ty {
        Scalar::Word(width) => u16::from(width),
        Scalar::Field(tower) => tower.bits() as u16,
        Scalar::Int(_) => 0,
    }
}

fn field_of(ty: Scalar) -> Option<Tower> {
    match ty {
        Scalar::Field(tower) => Some(tower),
        Scalar::Word(_) | Scalar::Int(_) => None,
    }
}
