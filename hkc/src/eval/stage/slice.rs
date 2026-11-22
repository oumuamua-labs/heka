// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::cmp::Reverse;
use std::collections::HashMap;
use std::mem;

use crate::eval::Interpreter;
use crate::eval::builtins::{self, Builtin};
use crate::eval::check::{Arm, Checked, EffectKind, Looped};
use crate::eval::fault::{Error, Fault, Result, Tag};
use crate::eval::prim::Entry;
use crate::eval::term::{Arg, Graph, Op, Phase, Scalar, TermId};
use crate::eval::types::{self, Type};
use crate::eval::value::{Field, Repr, Value, Word};
use crate::source::Span;

use super::shape::Encoder;
use super::{NONE, Plan, range};

/// What each column of the slice records on each row of its loop.
#[derive(Clone, Copy)]
pub(super) enum Source {
    /// The value of this fixed term.
    Term(u32),

    /// Whether the row takes this path of the loop.
    Path(u32),

    /// Whether every condition in this range of the check's guards holds.
    Guards((u32, u32)),

    /// Whether every arm in this range of the arms staging collects holds.
    Arms((u32, u32)),

    /// Whether this nested loop ran during the row.
    Ran(u32),

    /// Whether the row comes before this row of its run.
    Below(u32),
}

/// Column the slice fills over the rows of `owner`, repeating
/// its last value on rows where no reader runs. It stays `aligned`
/// while every value computed for its rows equals its row.
pub(super) struct Request {
    pub(super) source: Source,
    pub(super) owner: u32,
    pub(super) ty: Scalar,
    pub(super) encoder: Encoder,
    pub(super) aligned: bool,

    common: u32,
}

/// The loop whose rows each effect or call runs on, and the
/// request for its guard column where it has guards there.
#[derive(Clone, Copy)]
pub(super) struct Context {
    pub(super) rows: u32,
    pub(super) guard: Option<u32>,
}

/// Witness term that checks its operands or arises free, with
/// the arms it sits in and the request for the column of rows it
/// runs on, none at table top, where the slice decides once.
#[derive(Clone, Copy)]
pub(super) struct Guard {
    pub(super) term: u32,
    pub(super) arms: (u32, u32),
    pub(super) request: u32,
}

/// The columns staging asks the slice to fill, and the rows
/// each loop start, call and effect reads its operands on.
#[derive(Default)]
pub(super) struct Wants {
    pub(super) map: HashMap<(u32, u32), u32>,
    pub(super) requests: Vec<Request>,
    pub(super) uses: Vec<u32>,
    pub(super) paths: Vec<u32>,
    pub(super) outer: Vec<u32>,
    pub(super) ran: Vec<u32>,
    pub(super) sites: Vec<Context>,
    pub(super) effects: Vec<Context>,
    pub(super) arms: Vec<(TermId, bool)>,
    pub(super) guards: Vec<Guard>,
}

impl Wants {
    fn term(
        &mut self,
        checked: &Checked,
        plan: &Plan,
        arg: Arg,
        at: u32,
        index: bool,
    ) -> Result<()> {
        let Arg::Term(term) = arg else {
            return Ok(());
        };

        let data = checked.graph.data(term);

        if data.phase != Phase::Fixed {
            return Ok(());
        }

        let key = (term.index() as u32, at);

        let request = match self.map.get(&key) {
            Some(&request) => request,
            None => {
                let common = plan.common(plan.loop_of[term.index()], at);

                if common == NONE {
                    return Ok(());
                }

                let ty = match checked.graph.resolve(data.ty) {
                    Scalar::Int(_) if !index => {
                        return Err(Error::from(Fault::OpenWidth(None)).at(data.span));
                    }
                    ty => ty,
                };

                let request = self.push(Request {
                    source: Source::Term(key.0),
                    owner: at,
                    ty,
                    encoder: Encoder::new(ty),
                    aligned: true,
                    common,
                });

                self.map.insert(key, request);

                request
            }
        };

        if !index {
            self.uses[request as usize] += 1;
        }

        Ok(())
    }

    fn bit(&mut self, source: Source, at: u32) -> u32 {
        let request = self.push(Request {
            source,
            owner: at,
            ty: Scalar::Word(1),
            encoder: Encoder::new(Scalar::Word(1)),
            aligned: false,
            common: at,
        });

        self.uses[request as usize] += 1;

        request
    }

    fn context(
        &mut self,
        plan: &Plan,
        owner: Option<u32>,
        guards: (u32, u32),
        span: Span,
    ) -> Result<Context> {
        let rows = match owner {
            Some(at) if !plan.witness[at as usize] => {
                return Err(Error::from(Fault::SliceEffect).at(span));
            }
            Some(at) => at,
            None => NONE,
        };

        let guard = (guards.1 > 0 && rows != NONE).then(|| self.bit(Source::Guards(guards), rows));

        Ok(Context { rows, guard })
    }

    fn push(&mut self, request: Request) -> u32 {
        self.requests.push(request);
        self.uses.push(0);

        self.requests.len() as u32 - 1
    }
}

/// How the slice evaluates each fixed term.
#[derive(Clone, Copy)]
enum Step {
    /// Call of this builtin on the term's operands.
    Call(&'static Builtin),

    /// Cast by this builtin to the term's type.
    Cast(&'static Builtin),

    /// Bits of the leaves before its bounds, read as the term's type.
    Slice,

    /// Bit its position picks, by the rule of the type `bit`.
    Bit,

    /// The arm its condition picks.
    Select,

    /// The element its index picks.
    Stream,

    /// Its one operand, which commit forces into its column.
    Commit,
}

/// Arm of `if` on fixed test in `table`.
#[derive(Clone, Copy)]
struct Gate {
    start: u32,
    end: u32,
    test: u32,
    holds: bool,
    table: u32,
}

/// Step of the scope's program, at the term id where each walk
/// over the scope meets it. Scopes are loop bodies and table tops.
#[derive(Clone, Copy)]
struct Event {
    at: u32,
    kind: Kind,
}

/// What each event of the scope's program does.
#[derive(Clone, Copy)]
enum Kind {
    Gate {
        end: u32,
        test: u32,
        holds: bool,
    },

    Child(u32),

    Eval {
        register: u32,
        ty: Scalar,
        step: Step,
    },

    Bound {
        count: u32,
    },
}

/// The program of the loop's body and the range of its counters.
#[derive(Clone, Copy, Default)]
struct Scope {
    events: (u32, u32),
    counters: (u32, u32),
}

/// Fixed assertion the slice decides on each row of its scope
/// where its guards hold, refusing the first row its bit is 0.
#[derive(Clone, Copy)]
struct Assertion {
    register: u32,
    guards: (u32, u32),
    span: Span,
}

/// Fixed binding leaf of the loop, which the slice steps from row to row.
#[derive(Clone, Copy)]
struct Counter {
    leaf: u32,
    register: u32,
    ty: Scalar,
}

/// The public slice of the check, run row by row. Every fixed term has its
/// register and the clock of its last evaluation, and every loop the
/// clock its row began at, which tells fresh values from stale ones.
pub(super) struct Slice<'a> {
    pub(super) requests: Vec<Request>,
    pub(super) trips: Vec<Option<u32>>,
    pub(super) runs: Vec<u32>,

    checked: &'a Checked,
    plan: &'a Plan,
    arms: &'a [(TermId, bool)],
    slots: Vec<u32>,
    registers: Vec<Value>,
    stamps: Vec<u64>,
    epochs: Vec<u64>,
    clock: u64,
    events: Vec<Event>,
    scopes: Vec<Scope>,
    counters: Vec<Counter>,
    roots: Vec<(u32, u32)>,
    open: Vec<(u32, bool)>,
    owned: Vec<u32>,
    offsets: Vec<u32>,
    assertions: Vec<Assertion>,
    decided: Vec<u32>,
    scratch: Vec<Value>,
}

impl<'a> Slice<'a> {
    pub(super) fn new(
        checked: &'a Checked,
        plan: &'a Plan,
        requests: Vec<Request>,
        arms: &'a [(TermId, bool)],
    ) -> Result<Self> {
        let graph = &checked.graph;
        let loops = checked.loops.len();

        let mut slots = vec![NONE; graph.len()];
        let mut fixed = 0;

        for id in graph.ids() {
            if graph.data(id).phase == Phase::Fixed {
                slots[id.index()] = fixed;
                fixed += 1;
            }
        }

        let (owned, offsets) = owned(&requests, loops);
        let (assertions, decided) = assertions(checked, &slots, loops);

        let mut slice = Self {
            requests,
            trips: vec![None; loops],
            runs: vec![0; loops],
            checked,
            plan,
            arms,
            slots,
            registers: vec![Value::NIL; fixed as usize],
            stamps: vec![0; fixed as usize],
            epochs: vec![0; loops],
            clock: 0,
            events: Vec::new(),
            scopes: vec![Scope::default(); loops],
            counters: Vec::new(),
            roots: Vec::with_capacity(checked.tabled.len() + 1),
            open: Vec::new(),
            owned,
            offsets,
            assertions,
            decided,
            scratch: Vec::new(),
        };

        slice.compile()?;

        Ok(slice)
    }

    /// Runs the top of each table once, and each loop in it
    /// once per row of the surrounding loop that reaches it.
    pub(super) fn run(&mut self, interp: &mut Interpreter) -> Result<()> {
        for table in 0..self.roots.len() {
            let program = self.roots[table];
            self.walk(interp, program)?;
            self.decide(self.scopes.len() + table)?;
        }

        Ok(())
    }

    /// The value the slice computed last for the fixed term `term`.
    pub(super) fn value(&self, term: u32) -> &Value {
        &self.registers[self.slots[term as usize] as usize]
    }

    /// Tells whether every condition in `guards`
    /// holds on the values the slice computed last.
    pub(super) fn holds(&self, guards: &[(TermId, bool)]) -> Result<bool> {
        for &(test, holds) in guards {
            if self.bit(self.slots[test.index()])? != holds {
                return Ok(false);
            }
        }

        Ok(true)
    }

    /// The requests the slice fills over the rows of loop `at`.
    pub(super) fn owned(&self, at: u32) -> &[u32] {
        let (start, end) = (self.offsets[at as usize], self.offsets[at as usize + 1]);

        &self.owned[start as usize..end as usize]
    }

    fn compile(&mut self) -> Result<()> {
        let (checked, plan) = (self.checked, self.plan);
        let graph = &checked.graph;

        let mut gates: Vec<Gate> = checked
            .arms
            .iter()
            .filter(|arm| arm.range.0 < arm.range.1)
            .map(|arm| Gate {
                start: arm.range.0,
                end: arm.range.1,
                test: arm.test.index() as u32,
                holds: arm.holds,
                table: plan.table_of[arm.test.index()],
            })
            .collect();

        gates.sort_by_key(|gate| (gate.start, Reverse(gate.end)));

        let mut pending = Vec::new();

        let program = self.scope(&gates, &mut pending, (0, graph.len() as u32), NONE, 0)?;

        self.roots.push(program);

        for (at, tabled) in checked.tabled.iter().enumerate() {
            let program = self.scope(&gates, &mut pending, tabled.range, NONE, at as u32 + 1)?;

            self.roots.push(program);
        }

        while let Some(at) = pending.pop() {
            let looped = &checked.loops[at as usize];
            let table = plan.table_of[looped.range.0 as usize];
            let events = self.scope(&gates, &mut pending, looped.range, at, table)?;
            let first = self.counters.len() as u32;

            for (leaf, (state, bound)) in looped.states.iter().zip(&looped.leaves).enumerate() {
                if let (Some(state), Phase::Fixed) = (state, bound.phase) {
                    self.counters.push(Counter {
                        leaf: leaf as u32,
                        register: self.slots[state.index()],
                        ty: graph.resolve(graph.data(*state).ty),
                    });
                }
            }

            self.scopes[at as usize] = Scope {
                events,
                counters: (first, self.counters.len() as u32 - first),
            };
        }

        Ok(())
    }

    /// Writes the program of the scope over `start..end`, the body
    /// of loop `at` or the top of `table`, and queues its loops.
    fn scope(
        &mut self,
        gates: &[Gate],
        pending: &mut Vec<u32>,
        (start, end): (u32, u32),
        at: u32,
        table: u32,
    ) -> Result<(u32, u32)> {
        let (checked, plan) = (self.checked, self.plan);
        let graph = &checked.graph;
        let first = self.events.len() as u32;

        let mut gate = match at {
            NONE => gates.partition_point(|gate| gate.start < start),
            _ => gates.partition_point(|gate| gate.start <= start),
        };

        let mut id = start;
        while id < end {
            while let Some(&next) = gates.get(gate)
                && next.start == id
            {
                if next.table == table {
                    let kind = Kind::Gate {
                        end: next.end,
                        test: self.slots[next.test as usize],
                        holds: next.holds,
                    };

                    self.events.push(Event { at: id, kind });
                }

                gate += 1;
            }

            let owner = plan.table_of[id as usize];

            if owner != table {
                id = checked.tabled[owner as usize - 1].range.1;
                gate = gates.partition_point(|other| other.start < id);

                continue;
            }

            let inner = plan.loop_of[id as usize];

            if inner != at {
                let child = plan.child(inner, at);

                self.events.push(Event {
                    at: id,
                    kind: Kind::Child(child),
                });

                pending.push(child);

                id = checked.loops[child as usize].range.1;
                gate = gates.partition_point(|other| other.start < id);

                continue;
            }

            if let Some(step) = step(graph, TermId::new(id))? {
                let kind = Kind::Eval {
                    register: self.slots[id as usize],
                    ty: graph.resolve(graph.data(TermId::new(id)).ty),
                    step,
                };

                self.events.push(Event { at: id, kind });
            }

            let data = graph.data(TermId::new(id));

            if data.phase == Phase::Witness && data.op == Op::Stream {
                let count = graph.args(TermId::new(id)).len() as u32 - 1;
                self.events.push(Event {
                    at: id,
                    kind: Kind::Bound { count },
                });
            }

            id += 1;
        }

        Ok((first, self.events.len() as u32 - first))
    }

    fn walk(&mut self, interp: &mut Interpreter, (first, len): (u32, u32)) -> Result<()> {
        let base = self.open.len();
        for index in first..first + len {
            let event = self.events[index as usize];
            while self.open.len() > base
                && self.open.last().is_some_and(|&(end, _)| end <= event.at)
            {
                self.open.pop();
            }

            let active = self.open.last().is_none_or(|&(_, active)| active);

            match event.kind {
                Kind::Gate { end, test, holds } => {
                    let taken = active && self.bit(test)? == holds;
                    self.open.push((end, taken));
                }
                Kind::Child(child) if active => self.repeat(interp, child)?,
                Kind::Eval { register, ty, step } if active => {
                    self.eval(interp, event.at, register, ty, step)?;
                }
                Kind::Bound { count } if active => self.bound(event.at, count)?,
                Kind::Child(_) | Kind::Eval { .. } | Kind::Bound { .. } => {}
            }
        }

        self.open.truncate(base);

        Ok(())
    }

    fn repeat(&mut self, interp: &mut Interpreter, at: u32) -> Result<()> {
        let (checked, plan) = (self.checked, self.plan);
        let looped = &checked.loops[at as usize];
        let leaves = looped.leaves.len();
        let scope = self.scopes[at as usize];

        for index in range(scope.counters) {
            let counter = self.counters[index];
            let start = self.operand(looped.starts[counter.leaf as usize]);

            self.registers[counter.register as usize] =
                cast(start, counter.ty).map_err(|error| error.at(looped.span))?;
        }

        let mut trip = 0u32;
        loop {
            self.clock += 1;
            self.epochs[at as usize] = self.clock;

            for index in range(scope.counters) {
                let register = self.counters[index].register;

                self.stamps[register as usize] = self.clock;
            }

            self.walk(interp, scope.events)?;
            self.decide(at as usize)?;

            let path = self.path(looped)?;

            if path.is_none() && self.onward(looped)? {
                return Err(Error::from(Fault::UnrollTrip(looped.unroll)).at(looped.span));
            }

            let grown = self.record(at, trip, path)?;

            match u64::try_from(grown) {
                Ok(0) => {}
                Ok(words) => interp
                    .meter
                    .grow(words)
                    .map_err(|error| error.at(looped.span))?,
                Err(_) => interp.meter.shrink(grown.unsigned_abs()),
            }

            let Some(path) = path else {
                break;
            };

            let mut next = mem::take(&mut self.scratch);

            next.clear();
            next.extend(range(scope.counters).map(|index| {
                let leaf = self.counters[index].leaf as usize;

                self.operand(looped.nexts[path * leaves + leaf])
            }));

            for (index, value) in range(scope.counters).zip(next.drain(..)) {
                let counter = self.counters[index];
                self.registers[counter.register as usize] =
                    cast(value, counter.ty).map_err(|error| error.at(looped.span))?;
            }

            self.scratch = next;

            trip = trip
                .checked_add(1)
                .ok_or_else(|| Error::from(Fault::Items(u64::from(u32::MAX))).at(looped.span))?;

            interp.charge(1).map_err(|error| error.at(looped.span))?;
        }

        match self.trips[at as usize] {
            Some(known) if known != trip && plan.witness[at as usize] => {
                Err(Error::from(Fault::TripChanges).at(looped.span))
            }
            _ => {
                self.trips[at as usize] = Some(trip);
                self.runs[at as usize] += 1;

                Ok(())
            }
        }
    }

    fn eval(
        &mut self,
        interp: &mut Interpreter,
        at: u32,
        register: u32,
        ty: Scalar,
        step: Step,
    ) -> Result<()> {
        let checked = self.checked;
        let term = TermId::new(at);
        let span = checked.graph.data(term).span;
        let args = checked.graph.args(term);

        let mut scratch = mem::take(&mut self.scratch);

        scratch.clear();

        let value =
            match step {
                Step::Call(builtin) => {
                    scratch.extend(args.iter().map(|&arg| self.operand(arg)));

                    call(interp, builtin, &scratch, span)
                }
                Step::Cast(builtin) => type_of(ty).and_then(|ty| {
                    scratch.push(ty);
                    scratch.push(self.operand(args[0]));

                    call(interp, builtin, &scratch, span)
                }),
                Step::Slice => {
                    let (leaves, bounds) = args.split_at(args.len() - 2);

                    scratch.extend(leaves.iter().map(|&arg| self.operand(arg)));

                    self.window(interp, &scratch, bounds, ty)
                }
                Step::Bit => {
                    builtins::bit(interp, &self.operand(args[0]), &self.operand(args[1]), span)
                }
                Step::Select => match self.operand(args[0]).word() {
                    Some((1, 1)) => Ok(self.operand(args[1])),
                    Some((1, 0)) => Ok(self.operand(args[2])),
                    _ => Err(Fault::Form("stage", "bit in every condition").into()),
                },
                Step::Stream => builtins::index("nth", &self.operand(args[0])).and_then(|at| {
                    match args[1..].get(at) {
                        Some(&element) => Ok(self.operand(element)),
                        None => Err(Fault::Index {
                            index: at as u64,
                            count: (args.len() - 1) as u64,
                        }
                        .into()),
                    }
                }),
                Step::Commit => Ok(self.operand(args[0])),
            };

        self.scratch = scratch;

        let value = value
            .and_then(|value| cast(value, ty))
            .map_err(|error| error.at(span))?;

        self.registers[register as usize] = value;
        self.stamps[register as usize] = self.clock;

        Ok(())
    }

    fn window(
        &self,
        interp: &mut Interpreter,
        leaves: &[Value],
        bounds: &[Arg],
        ty: Scalar,
    ) -> Result<Value> {
        let start = builtins::index("slice", &self.operand(bounds[0]))?;
        let end = builtins::index("slice", &self.operand(bounds[1]))?;

        let width = match ty {
            Scalar::Word(width) => u32::from(width),
            Scalar::Field(tower) => tower.bits(),
            Scalar::Int(_) => return Err(Fault::NoBits(Tag::Int).into()),
        };

        if end.checked_sub(start) != Some(width as usize) {
            return Err(Fault::Form("stage", "slice as wide as its type").into());
        }

        let bits = types::window(interp, leaves, start, width).unwrap_or_else(|| {
            Err(Fault::Form("stage", "word or field leaves in every slice").into())
        })?;

        types::of_bits(ty, bits)
    }

    fn bound(&self, at: u32, count: u32) -> Result<()> {
        let graph = &self.checked.graph;
        let term = TermId::new(at);
        let span = graph.data(term).span;

        let index = builtins::index("nth", &self.operand(graph.args(term)[0]))
            .map_err(|error| error.at(span))?;

        match index < count as usize {
            true => Ok(()),
            false => Err(Error::from(Fault::Index {
                index: index as u64,
                count: u64::from(count),
            })
            .at(span)),
        }
    }

    fn decide(&self, scope: usize) -> Result<()> {
        let (start, end) = (
            self.decided[scope] as usize,
            self.decided[scope + 1] as usize,
        );
        for assertion in &self.assertions[start..end] {
            let guards = &self.checked.guards[range(assertion.guards)];
            if self.holds(guards)? && !self.bit(assertion.register)? {
                return Err(Error::from(Fault::FixedAssertion).at(assertion.span));
            }
        }

        Ok(())
    }

    fn path(&self, looped: &Looped) -> Result<Option<usize>> {
        let mut start = 0;
        for (path, &end) in looped.ends.iter().enumerate() {
            if self.holds(&looped.guards[start..end])? {
                return Ok(Some(path));
            }

            start = end;
        }

        Ok(None)
    }

    fn onward(&self, looped: &Looped) -> Result<bool> {
        let mut start = 0;
        for &end in &looped.onward_ends {
            if self.holds(&looped.onward[start..end])? {
                return Ok(true);
            }

            start = end;
        }

        Ok(false)
    }

    fn record(&mut self, at: u32, row: u32, path: Option<usize>) -> Result<i64> {
        let checked = self.checked;
        let (first, last) = (self.offsets[at as usize], self.offsets[at as usize + 1]);

        let mut grown = 0;
        for position in first..last {
            let index = self.owned[position as usize] as usize;
            let (source, common) = (self.requests[index].source, self.requests[index].common);

            let (value, fresh) = match source {
                Source::Term(term) if self.fresh(term, common) => {
                    let span = checked.graph.data(TermId::new(term)).span;
                    let value = number(self.value(term)).map_err(|error| error.at(span))?;

                    (value, true)
                }
                Source::Term(_) => (self.requests[index].encoder.last(), false),
                Source::Path(taken) => (u128::from(path == Some(taken as usize)), false),
                Source::Guards(guards) => (
                    u128::from(self.holds(&checked.guards[range(guards)])?),
                    false,
                ),
                Source::Arms(arms) => (u128::from(self.holds(&self.arms[range(arms)])?), false),
                Source::Ran(child) => (
                    u128::from(self.epochs[child as usize] > self.epochs[at as usize]),
                    false,
                ),
                Source::Below(count) => (u128::from(row < count), false),
            };

            let request = &mut self.requests[index];

            if fresh && value != u128::from(row) {
                request.aligned = false;
            }

            grown += request.encoder.push(value);
        }

        Ok(grown)
    }

    fn fresh(&self, term: u32, common: u32) -> bool {
        let home = self.plan.loop_of[term as usize] as usize;
        let stamp = self.stamps[self.slots[term as usize] as usize];

        stamp >= self.epochs[home] && self.epochs[home] >= self.epochs[common as usize]
    }

    fn bit(&self, register: u32) -> Result<bool> {
        match self.registers[register as usize].word() {
            Some((1, bits)) => Ok(bits == 1),
            _ => Err(Fault::Form("stage", "bit in every condition").into()),
        }
    }

    fn operand(&self, arg: Arg) -> Value {
        match arg {
            Arg::Term(term) => self.registers[self.slots[term.index()] as usize].clone(),
            Arg::Const(at) => self.checked.graph.consts()[at as usize].clone(),
        }
    }
}

/// Marks the terms staging keeps, every live witness term and every
/// result of calls, refusing any in loops with no witness binding.
pub(super) fn kept(checked: &Checked, plan: &Plan) -> Result<Vec<bool>> {
    let graph = &checked.graph;

    let mut kept = vec![false; graph.len()];
    for id in graph.ids() {
        let data = graph.data(id);

        let keep = matches!(data.op, Op::Returned(_) | Op::Input)
            || checked.live.contains(id)
                && data.phase == Phase::Witness
                && !matches!(data.op, Op::Placeholder | Op::Recurred);

        if keep {
            plan.rows(checked, plan.loop_of[id.index()])?;
        }

        kept[id.index()] = keep;
    }

    Ok(kept)
}

/// Asks for every fixed column the kept terms, the kept states of each
/// loop, the calls and the effects read, each over the rows reading it.
pub(super) fn wants(checked: &Checked, plan: &Plan, kept: &[bool]) -> Result<Wants> {
    let graph = &checked.graph;

    let mut wants = Wants {
        paths: vec![NONE; checked.loops.len()],
        outer: vec![NONE; checked.loops.len()],
        ran: vec![NONE; checked.loops.len()],
        ..Wants::default()
    };

    for id in graph.ids() {
        if !kept[id.index()] {
            continue;
        }

        let at = plan.loop_of[id.index()];
        let stream = graph.data(id).op == Op::Stream;

        for (position, &arg) in graph.args(id).iter().enumerate() {
            wants.term(checked, plan, arg, at, stream && position == 0)?;
        }
    }

    for &at in &plan.order {
        if !plan.witness[at as usize] {
            continue;
        }

        let looped = &checked.loops[at as usize];
        let leaves = looped.leaves.len();

        let outer = match plan.parents[at as usize] {
            Some(parent) => plan.rows(checked, parent)?,
            None => NONE,
        };

        wants.outer[at as usize] = outer;

        if outer != NONE {
            wants.ran[at as usize] = wants.bit(Source::Ran(at), outer);
        }

        wants.paths[at as usize] = wants.requests.len() as u32;

        for path in 0..looped.ends.len() {
            wants.bit(Source::Path(path as u32), at);
        }

        for (leaf, state) in looped.states.iter().enumerate() {
            let Some(state) = state else {
                continue;
            };

            if !kept[state.index()] {
                continue;
            }

            wants.term(checked, plan, looped.starts[leaf], outer, false)?;

            for path in 0..looped.ends.len() {
                wants.term(checked, plan, looped.nexts[path * leaves + leaf], at, false)?;
            }
        }
    }

    for site in &checked.sites {
        let context = wants.context(plan, site.owner, site.guards, site.span)?;

        for &arg in &checked.args[range(site.args)] {
            wants.term(checked, plan, arg, context.rows, false)?;
        }

        wants.sites.push(context);
    }

    for effect in &checked.effects {
        let context = wants.context(plan, effect.owner, effect.guards, effect.span)?;

        for &arg in &checked.args[range(effect.args)] {
            wants.term(checked, plan, arg, context.rows, false)?;
        }

        wants.effects.push(context);
    }

    let mut sorted: Vec<&Arm> = checked.arms.iter().collect();

    sorted.sort_by_key(|arm| (arm.range.0, Reverse(arm.range.1)));

    let mut open: Vec<&Arm> = Vec::new();
    let mut next = 0;
    let mut inputs = Vec::new();

    for id in graph.ids() {
        let guarded = kept[id.index()]
            && graph.data(id).phase == Phase::Witness
            && (graph.data(id).op == Op::Hint
                || graph.entry(id, &mut inputs).is_some_and(Entry::checks));

        if !guarded {
            continue;
        }

        let (at, table) = (plan.loop_of[id.index()], plan.table_of[id.index()]);
        let term = id.index() as u32;

        open.retain(|arm| arm.range.1 > term);

        while let Some(&arm) = sorted.get(next)
            && arm.range.0 <= term
        {
            if arm.range.1 > term {
                open.push(arm);
            }

            next += 1;
        }

        let start = wants.arms.len() as u32;

        wants.arms.extend(
            open.iter()
                .filter(|arm| {
                    let test = arm.test.index();

                    plan.loop_of[test] == at && plan.table_of[test] == table
                })
                .map(|arm| (arm.test, arm.holds)),
        );

        let arms = (start, wants.arms.len() as u32 - start);

        if arms.1 == 0 {
            continue;
        }

        let request = match at {
            NONE => NONE,
            _ => wants.bit(Source::Arms(arms), at),
        };

        wants.guards.push(Guard {
            term,
            arms,
            request,
        });
    }

    for id in graph.ids() {
        let (at, data) = (plan.loop_of[id.index()], graph.data(id));
        let stream = kept[id.index()] && data.phase == Phase::Witness && data.op == Op::Stream;

        if !stream || at == NONE {
            continue;
        }

        let elements = graph.args(id).len() as u32 - 1;
        let request = wants.bit(Source::Below(elements), at);

        wants.guards.push(Guard {
            term: id.index() as u32,
            arms: (0, 0),
            request,
        });
    }

    Ok(wants)
}

fn owned(requests: &[Request], loops: usize) -> (Vec<u32>, Vec<u32>) {
    let mut offsets = vec![0; loops + 1];
    for request in requests {
        offsets[request.owner as usize + 1] += 1;
    }

    for at in 1..offsets.len() {
        offsets[at] += offsets[at - 1];
    }

    let mut next = offsets.clone();
    let mut owned = vec![0; requests.len()];

    for (index, request) in requests.iter().enumerate() {
        let slot = &mut next[request.owner as usize];

        owned[*slot as usize] = index as u32;

        *slot += 1;
    }

    (owned, offsets)
}

fn assertions(checked: &Checked, slots: &[u32], loops: usize) -> (Vec<Assertion>, Vec<u32>) {
    let mut scoped: Vec<(usize, Assertion)> = checked
        .effects
        .iter()
        .filter(|effect| effect.kind == EffectKind::Assert)
        .filter_map(|effect| match checked.args[range(effect.args)] {
            [Arg::Term(term)] if checked.graph.data(term).phase == Phase::Fixed => {
                let scope = effect
                    .owner
                    .map_or(loops + effect.table as usize, |at| at as usize);

                let assertion = Assertion {
                    register: slots[term.index()],
                    guards: effect.guards,
                    span: effect.span,
                };

                Some((scope, assertion))
            }
            _ => None,
        })
        .collect();

    scoped.sort_by_key(|&(scope, _)| scope);

    let mut decided = vec![0; loops + checked.tabled.len() + 2];
    for &(scope, _) in &scoped {
        decided[scope + 1] += 1;
    }

    for at in 1..decided.len() {
        decided[at] += decided[at - 1];
    }

    let assertions = scoped.into_iter().map(|(_, assertion)| assertion).collect();

    (assertions, decided)
}

fn step(graph: &Graph, id: TermId) -> Result<Option<Step>> {
    let data = graph.data(id);

    if data.phase != Phase::Fixed {
        return Ok(None);
    }

    let rule = |name: &str| {
        builtins::named(name).ok_or_else(|| {
            Error::from(Fault::Form("stage", "rule for every fixed operation")).at(data.span)
        })
    };

    let step = match data.op {
        Op::Prim("as") => Step::Cast(rule("as")?),
        Op::Prim("slice") => Step::Slice,
        Op::Prim("bit") => Step::Bit,
        Op::Prim(name) => Step::Call(rule(name)?),
        Op::Select => Step::Select,
        Op::Stream => Step::Stream,
        Op::Commit => Step::Commit,
        _ => return Ok(None),
    };

    Ok(Some(step))
}

/// Gives `value` the type `ty` of its fixed term, turning
/// static integers into the word or field element they stand for.
fn cast(value: Value, ty: Scalar) -> Result<Value> {
    match (&value.0, ty) {
        (Repr::Int(int), Scalar::Word(width)) => match Word::from_static(width, *int) {
            Some(word) => Ok(Value(Repr::Word(word))),
            None => Err(Fault::DoesNotFit {
                value: *int,
                into: Tag::Word(width),
            }
            .into()),
        },
        (Repr::Int(int), Scalar::Field(tower)) => match Field::from_static(tower, *int) {
            Some(field) => Ok(Value(Repr::Field(field))),
            None => Err(Fault::DoesNotFit {
                value: *int,
                into: Tag::Field(tower),
            }
            .into()),
        },
        _ => Ok(value),
    }
}

fn number(value: &Value) -> Result<u128> {
    match &value.0 {
        Repr::Word(word) => Ok(u128::from(word.bits())),
        Repr::Field(field) => Ok(field.flat()),
        Repr::Int(int) => int
            .unsigned()
            .ok_or_else(|| Fault::Form("stage", "natural number in every index column").into()),
        _ => Err(Fault::Form("stage", "word or field in every fixed column").into()),
    }
}

fn type_of(ty: Scalar) -> Result<Value> {
    match ty {
        Scalar::Word(width) => Ok(Value(Repr::Type(Type::Uint(width)))),
        Scalar::Field(tower) => Ok(Value(Repr::Type(Type::Field(tower)))),
        Scalar::Int(_) => Err(Fault::Form("stage", "cast to sized type").into()),
    }
}

fn call(
    interp: &mut Interpreter,
    builtin: &'static Builtin,
    args: &[Value],
    span: Span,
) -> Result<Value> {
    match builtin.op {
        builtins::Op::Function(run) => run(interp, args, span),
        _ => Err(Fault::Form("stage", "function for every fixed operation").into()),
    }
}
