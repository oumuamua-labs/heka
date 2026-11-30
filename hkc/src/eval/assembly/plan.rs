// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::borrow::Cow;
use std::collections::HashMap;

use heka_rt::ast;
use heka_rt::field::{Limbs, Tower};
use heka_rt::fill;
use heka_rt::plan::{self, Plan, Values};
use heka_rt::shape::range;
use hekate_math::{Block256, TowerField};
use hekate_program::constraint::builder::ConstraintSystem;
use hekate_program::constraint::{ConstraintExpr, ExprId};
use hekate_program::{ProgramInstance, ProgramWitness};
use zeroize::Zeroizing;

use crate::eval::Interpreter;
use crate::eval::check::Protocol;
use crate::eval::fault::{Error, Fault, Result, Tag};
use crate::eval::layout;
use crate::eval::native::LINKED;
use crate::eval::prim::{Build, Entry};
use crate::eval::stage::{self, Constant, Staged};
use crate::eval::term::{self, Op, Scalar, SeedKind};
use crate::eval::types;
use crate::eval::value::{Field, Repr, Value, Word};

use super::{Assembly, roots, since};

/// Plan of one assembly in the making, the arguments
/// and constants its nodes, calls, states and paths name.
struct Lowering<'a> {
    assembly: &'a Assembly,
    args: Vec<plan::Arg>,
    consts: Vec<plan::Const>,
    strided: Vec<plan::Strided>,
    known: HashMap<(Limbs, u16, Option<Tower>), u32>,
}

impl Lowering<'_> {
    fn node(&mut self, table: usize, node: u32) -> Result<plan::Node> {
        let assembly = self.assembly;
        let layout = &assembly.layout;
        let schedule = layout.schedule();
        let staged = schedule.staged();
        let data = staged.nodes()[node as usize];
        let args = &staged.args()[range(data.args)];
        let field = field_of(data.ty);

        let (op, args) = match data.op {
            Op::Input(slot) => (plan::Op::Input(slot), (0, 0)),
            Op::Column(column) => (plan::Op::Fixed(column), (0, 0)),
            Op::State => (self.state(node), (0, 0)),
            Op::Hint => (plan::Op::Hint, self.args(args, |_| field, None)?),
            Op::Stream => match staged.strided(node) {
                Some(tape) => {
                    self.strided.push(plan::Strided {
                        first: tape.first,
                        base: tape.base,
                        stride: tape.stride,
                        count: tape.count,
                    });

                    (plan::Op::Tape(self.strided.len() as u32 - 1), (0, 0))
                }
                None => (plan::Op::Stream, self.args(args, |_| field, None)?),
            },
            Op::Returned(call) => (plan::Op::Returned(call), (0, 0)),
            Op::Computed(name) => match layout.computed(node) {
                Some(entry) => (
                    plan::Op::Computed(entry.kernel()),
                    self.operands(args, entry)?,
                ),
                None => (divide(data, name)?, self.args(args, |_| None, None)?),
            },
            Op::Prim(_) | Op::Select => match layout.entry(node) {
                Some(entry) if !layout.asserted(node) => {
                    (plan::Op::Entry(entry.kernel()), self.operands(args, entry)?)
                }
                _ => (plan::Op::Zero, (0, 0)),
            },
            Op::Gather if args.is_empty() => {
                return Err(Error::from(Fault::Miscount("nth")).at(data.span));
            }
            Op::Gather => (
                plan::Op::Gather,
                self.args(args, |at| field.filter(|_| at > 0), None)?,
            ),
            Op::Commit => (plan::Op::Commit, self.args(args, |_| field, None)?),
            Op::Placeholder | Op::Recurred => (plan::Op::Zero, (0, 0)),
        };

        let gates = layout.selection().nodes[node as usize];

        Ok(plan::Node {
            op,
            args,
            width: width(data.ty),
            field,
            row: schedule.row(node),
            scope: schedule.scope(node),
            guard: iterations(staged.guard(node)),
            commits: layout.commits(node),
            values: assembly.placed.values[node as usize],
            cells: assembly.placed.cells[node as usize],
            define: self.gate(table, gates.define),
            copy: self.gate(table, gates.copy),
            check: self.gate(table, gates.check),
        })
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
        let start = self.args.len();

        for (at, &arg) in args.iter().enumerate() {
            let lowered = self.arg(arg, field(at), entry.map(|entry| (entry, at)))?;
            self.args.push(lowered);
        }

        Ok(since(start, self.args.len()))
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
            term::Arg::Term(term) => return Ok(plan::Arg::Node(term.index() as u32)),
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
            self.consts.push(constant);

            self.consts.len() as u32 - 1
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

    fn gate(&self, table: usize, gate: layout::Gate) -> plan::Gate {
        let assembly = self.assembly;
        match gate {
            layout::Gate::Always => plan::Gate::Always,
            layout::Gate::Never => plan::Gate::Never,
            layout::Gate::Bit(selector) => {
                let first = assembly.layout.selection().tables[table].0;

                plan::Gate::Pin(assembly.sheets[table].pins.0 + selector - first)
            }
        }
    }
}

/// Fills every table's trace from the circuit's non-static `inputs`,
/// as `run` takes them, through the plan the assembly lowers to.
pub(super) fn witness<F: TowerField>(
    assembly: &Assembly,
    interp: &mut Interpreter,
    inputs: &[Value],
) -> Result<(ProgramInstance<F>, ProgramWitness<F>)> {
    let staged = assembly.layout.schedule().staged();
    let inputs = coerced(assembly, interp, inputs)?;
    let leaves = leaves(staged, &inputs)?;
    let plan = lower(assembly)?;

    let hooks: Vec<fill::Native> = staged
        .tables()
        .iter()
        .filter_map(|table| table.native)
        .map(|at| LINKED[at as usize].hooks)
        .collect();

    Ok(fill::fill(&plan, leaves, &hooks).map_err(Fault::from)?)
}

pub(super) fn lower(assembly: &Assembly) -> Result<Plan<'_>> {
    let schedule = assembly.layout.schedule();
    let staged = schedule.staged();

    let mut lowering = Lowering {
        assembly,
        args: Vec::new(),
        consts: Vec::new(),
        strided: Vec::new(),
        known: HashMap::new(),
    };

    let mut node_tables = vec![0; staged.nodes().len()];
    let mut loop_tables = vec![0; staged.loops().len()];

    for (at, data) in staged.tables().iter().enumerate() {
        node_tables[range(data.nodes)].fill(at);
        loop_tables[range(data.loops)].fill(at);
    }

    let mut nodes = Vec::with_capacity(node_tables.len());
    for (node, &table) in node_tables.iter().enumerate() {
        nodes.push(lowering.node(table, node as u32)?);
    }

    let mut tables = Vec::with_capacity(staged.tables().len());
    let mut results = Vec::new();
    let mut natives = 0;

    for (at, data) in staged.tables().iter().enumerate() {
        let sheet = &assembly.sheets[at];
        let first = results.len();

        let native = match data.native {
            Some(_) => {
                natives += 1;

                Some(natives - 1)
            }
            None => None,
        };

        let returned = staged
            .calls()
            .iter()
            .find(|call| call.table as usize == at)
            .map(|call| call.results.0 as usize);

        for (offset, &arg) in staged.args()[range(data.results)].iter().enumerate() {
            let ready = match arg {
                term::Arg::Term(term) => schedule.ready(term.index() as u32),
                term::Arg::Const(_) => 0,
            };

            let field = returned.and_then(|node| field_of(staged.nodes()[node + offset].ty));

            results.push(plan::Leaf {
                arg: lowering.arg(arg, field, None)?,
                ready,
            });
        }

        tables.push(plan::Table {
            rows: sheet.grid.height.height,
            block: sheet.grid.height.block,
            blocks: sheet.grid.height.blocks,
            nodes: data.nodes,
            results: since(first, results.len()),
            calls: data.calls,
            places: sheet.places,
            types: sheet.types,
            pins: sheet.pins,
            pair: data.protocol == Protocol::Pair,
            host: schedule.host(at),
            native,
        });
    }

    let mut loops = Vec::with_capacity(loop_tables.len());
    let mut origins = Vec::new();
    let mut states = Vec::new();
    let mut paths = Vec::new();

    let (clocks, spans) = assembly.layout.clocks();

    for (looped, &table) in loop_tables.iter().enumerate() {
        let data = &staged.loops()[looped];
        let starts = assembly.sheets[table].grid.starts(looped as u32);
        let (origin, state, path) = (origins.len(), states.len(), paths.len());

        origins.extend(starts.iter().step_by(data.trip as usize + 1).copied());

        let carried = &staged.states()[range(data.states)];

        let field = |at: usize| field_of(staged.nodes()[carried[at].node as usize].ty);

        for (at, state) in carried.iter().enumerate() {
            states.push(plan::State {
                start: lowering.arg(state.start, field(at), None)?,
            });
        }

        for (at, path) in staged.paths()[range(data.paths)].iter().enumerate() {
            let gate = assembly.layout.selection().paths[data.paths.0 as usize + at];
            paths.push(plan::Path {
                next: lowering.args(&staged.args()[range(path.next)], field, None)?,
                gate: lowering.gate(table, gate),
            });
        }

        loops.push(plan::Loop {
            trip: data.trip,
            block: schedule.block(looped as u32),
            origins: since(origin, origins.len()),
            states: since(state, states.len()),
            paths: since(path, paths.len()),
            clock: spans[looped],
        });
    }

    let inputs: Vec<Vec<Option<Tower>>> = staged
        .tables()
        .iter()
        .map(|table| {
            staged.nodes()[range(table.nodes)]
                .iter()
                .filter(|node| matches!(node.op, Op::Input(_)))
                .map(|node| field_of(node.ty))
                .collect()
        })
        .collect();

    let mut calls = Vec::with_capacity(staged.calls().len());
    for (at, data) in staged.calls().iter().enumerate() {
        let row = schedule.call_row(at as u32);
        let callee = &inputs[data.table as usize];

        calls.push(plan::Call {
            owner: data.owner,
            selector: iterations(data.selector),
            table: data.table,
            args: lowering.args(
                &staged.args()[range(data.args)],
                |at| callee.get(at).copied().flatten(),
                None,
            )?,
            results: data.results,
            row,
            first: schedule.first_block(at as u32),
            per: staged.marked(data.owner, data.selector) as u32,
            early: data.results.1 > 0 && schedule.row(data.results.0) == row,
        });
    }

    let pins = assembly
        .pins
        .shapes
        .iter()
        .map(|pin| plan::Pin {
            column: pin.column,
            pack: pin.ty.pack(),
            shape: pin.shape,
        })
        .collect();

    let series = staged
        .columns()
        .iter()
        .enumerate()
        .map(|(at, column)| plan::Series {
            owner: column.owner,
            pack: column.ty.pack(),
            shape: column.shape(),
            rides: assembly.layout.rides(at as u32),
        })
        .collect();

    let pinned = &assembly.pins.values;
    let (store, runs, rows) = staged.stores();

    Ok(Plan {
        tables: Cow::Owned(tables),
        nodes: Cow::Owned(nodes),
        args: Cow::Owned(lowering.args),
        consts: Cow::Owned(lowering.consts),
        results: Cow::Owned(results),
        loops: Cow::Owned(loops),
        origins: Cow::Owned(origins),
        states: Cow::Owned(states),
        paths: Cow::Owned(paths),
        calls: Cow::Owned(calls),
        places: Cow::Borrowed(&assembly.placed.places),
        types: Cow::Borrowed(&assembly.placed.types),
        pins: Cow::Owned(pins),
        pinned: Values {
            store: pinned.store.view(),
            runs: Cow::Borrowed(&pinned.runs),
            rows: Cow::Borrowed(&pinned.rows),
        },
        series: Cow::Owned(series),
        clocks: Cow::Borrowed(clocks),
        strided: Cow::Owned(lowering.strided),
        staged: Values {
            store: store.view(),
            runs: Cow::Borrowed(runs),
            rows: Cow::Borrowed(rows),
        },
        slots: Cow::Borrowed(&assembly.pins.slots[range(assembly.sheets[0].slots)]),
    })
}

/// Writes one table's roots into a scratch builder and lowers the
/// nodes they reach to the constraints `rt::ast::replay` builds.
pub(super) fn constraints(assembly: &Assembly, table: usize) -> Result<ast::Constraints<'static>> {
    let cs = ConstraintSystem::<Block256>::new();

    roots::write(assembly, table, &mut Build::new(&cs), &mut Vec::new())?;

    let built = cs.build();
    let count = built.arena.len();

    let mut live = vec![false; count];
    for root in &built.roots {
        live[root.0 as usize] = true;
    }

    for at in (0..count).rev() {
        if !live[at] {
            continue;
        }

        match built.arena.get(ExprId(at as u32)) {
            ConstraintExpr::Add(x, y) | ConstraintExpr::Mul(x, y) => {
                live[x.0 as usize] = true;
                live[y.0 as usize] = true;
            }
            ConstraintExpr::Scale(_, x) => live[x.0 as usize] = true,
            ConstraintExpr::Sum(parts) => {
                for part in parts {
                    live[part.0 as usize] = true;
                }
            }
            ConstraintExpr::Cell(_) | ConstraintExpr::Const(_) => {}
        }
    }

    let survivors = live.iter().filter(|live| **live).count();

    let mut index = vec![u32::MAX; count];
    let mut nodes = Vec::with_capacity(survivors);
    let mut terms = Vec::new();
    let mut values = Vec::new();

    for at in (0..count).filter(|&at| live[at]) {
        let node = match built.arena.get(ExprId(at as u32)) {
            ConstraintExpr::Cell(cell) if cell.next_row => ast::Node::Next(cell.col_idx as u32),
            ConstraintExpr::Cell(cell) => ast::Node::Col(cell.col_idx as u32),
            ConstraintExpr::Const(value) => {
                values.push(value.0);

                ast::Node::Constant(values.len() as u32 - 1)
            }
            ConstraintExpr::Add(x, y) => ast::Node::Add(index[x.0 as usize], index[y.0 as usize]),
            ConstraintExpr::Mul(x, y) => ast::Node::Mul(index[x.0 as usize], index[y.0 as usize]),
            ConstraintExpr::Scale(scale, x) => {
                values.push(scale.0);

                ast::Node::Scale(values.len() as u32 - 1, index[x.0 as usize])
            }
            ConstraintExpr::Sum(parts) => {
                let start = terms.len() as u32;

                terms.extend(parts.iter().map(|part| index[part.0 as usize]));

                ast::Node::Sum(start, parts.len() as u32)
            }
        };

        index[at] = nodes.len() as u32;

        nodes.push(node);
    }

    let roots = built
        .roots
        .iter()
        .zip(&built.labels)
        .map(|(root, &label)| (index[root.0 as usize], label))
        .collect();

    Ok(ast::Constraints {
        nodes: Cow::Owned(nodes),
        terms: Cow::Owned(terms),
        values: Cow::Owned(values),
        roots: Cow::Owned(roots),
    })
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

    let mut flat = Vec::new();
    for input in inputs {
        flatten(input, &mut flat);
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

fn iterations(rows: stage::Rows) -> plan::Rows {
    match rows {
        stage::Rows::Every => plan::Rows::Every,
        stage::Rows::Marked(column) => plan::Rows::Marked(column),
        stage::Rows::Never => plan::Rows::Never,
    }
}

fn divide(data: stage::Node, name: &'static str) -> Result<plan::Op> {
    if data.args.1 != 2 {
        return Err(Error::from(Fault::Miscount(name)).at(data.span));
    }

    match (data.ty, name) {
        (Scalar::Word(_), "quot") => Ok(plan::Op::Divide { remainder: false }),
        (Scalar::Word(_), "rem" | "mod") => Ok(plan::Op::Divide { remainder: true }),
        _ => Err(Error::from(Fault::Lowering(name)).at(data.span)),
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
