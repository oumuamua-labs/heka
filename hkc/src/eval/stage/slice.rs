// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::cmp::Reverse;
use std::collections::HashMap;
use std::mem;

use heka_rt::field::Limbs;
use heka_rt::shape::range;

use crate::eval::Interpreter;
use crate::eval::builtins::{self, Builtin};
use crate::eval::check::fault::CheckFault;
use crate::eval::check::{Arm, Checked, EffectKind, Looped};
use crate::eval::fault::{Error, Fault, Result, Tag};
use crate::eval::prim::Entry;
use crate::eval::term::{Arg, Graph, Op, Phase, Scalar, SeedKind, TermId};
use crate::eval::types;
use crate::eval::value::{Field, Repr, Value, Word};
use crate::source::Span;

use super::fault::StageFault;
use super::shape::Encoder;
use super::{NONE, Plan, Strided};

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

    /// Whether the row's iteration reads one of the `count` items of
    /// its stream as request `index` names them, or comes below `count`
    /// where no request names them. The slice fills it once it ends.
    Picks { index: u32, count: u32 },
}

/// Item index each iteration of its loop names through one request, the
/// same on every run, kept where some stream reads the request as index.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Items {
    /// No stream reads the request as index.
    Unread,

    /// Item each iteration named on its fresh rows, none where none arose.
    Named(Vec<Option<u32>>),

    /// Iteration whose runs named different items, or item past `u32`.
    Broken,
}

impl Items {
    fn take(&mut self, row: u32, value: Limbs) -> i64 {
        let Self::Named(table) = self else {
            return 0;
        };

        let (at, held) = (row as usize, table.len() as i64);

        let item = match value {
            [low, 0] => u32::try_from(low).ok(),
            _ => None,
        };

        let named = item.filter(|&item| {
            table
                .get(at)
                .copied()
                .flatten()
                .is_none_or(|seen| seen == item)
        });

        let Some(item) = named else {
            *self = Self::Broken;

            return -held;
        };

        if table.len() <= at {
            table.resize(at + 1, None);
        }

        table[at] = Some(item);

        table.len() as i64 - held
    }
}

/// Items one stream over `len` items reads on the iterations of
/// its loop in turn, none where its index names none of them.
#[derive(Clone, Copy)]
pub(super) struct Picks<'a> {
    table: &'a [Option<u32>],
    len: u32,
}

impl<'a> Picks<'a> {
    /// Gives the item iteration `at` reads, none where it reads none.
    pub(super) fn item(self, at: usize) -> Option<u32> {
        self.table
            .get(at)
            .copied()
            .flatten()
            .filter(|&item| item < self.len)
    }

    /// Gives the item of each iteration in turn, up to the last that reads one.
    pub(super) fn items(self) -> impl Iterator<Item = Option<u32>> + Clone + 'a {
        let end = (0..self.table.len())
            .rev()
            .find(|&at| self.item(at).is_some())
            .map_or(0, |at| at + 1);

        (0..end).map(move |at| self.item(at))
    }
}

/// Column the slice fills over the rows of `owner`, repeating its
/// last value on rows where no reader runs. Its `items` keep the
/// item each iteration names where some stream reads it as index.
pub(super) struct Request {
    pub(super) source: Source,
    pub(super) owner: u32,
    pub(super) ty: Scalar,
    pub(super) encoder: Encoder,
    pub(super) items: Items,

    common: u32,
}

impl Request {
    fn picks(&self, len: u32) -> Option<Picks<'_>> {
        match &self.items {
            Items::Named(table) => Some(Picks { table, len }),
            Items::Unread | Items::Broken => None,
        }
    }
}

/// The loop whose rows each effect or call runs on, and the
/// request for its guard column where it has guards there.
#[derive(Clone, Copy)]
pub(super) struct Context {
    pub(super) rows: u32,
    pub(super) guard: Option<u32>,
}

/// Term that checks its operands, arises free or fills fixed column,
/// with the arms it sits in and the request for the column of rows
/// it runs on, none at table top, where the slice decides once.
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
    pub(super) reads: Vec<Guard>,
}

impl Wants {
    /// Gives the items stream `id` reads on its iterations in turn, none
    /// where its index names other items on other runs or `id` is no stream.
    pub(super) fn picks<'r>(
        &self,
        checked: &Checked,
        plan: &Plan,
        requests: &'r [Request],
        id: TermId,
    ) -> Option<Picks<'r>> {
        let graph = &checked.graph;
        let args = graph.args(id);

        let Some(&Arg::Term(index)) = args.first() else {
            return None;
        };

        let key = (index.index() as u32, plan.loop_of[id.index()]);
        let request = *self
            .map
            .get(&key)
            .filter(|_| graph.data(id).op == Op::Stream)?;

        requests[request as usize].picks(args.len() as u32 - 1)
    }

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
                        return Err(Error::from(CheckFault::OpenWidth(None)).at(data.span));
                    }
                    ty => ty,
                };

                let request = self.push(Request {
                    source: Source::Term(key.0),
                    owner: at,
                    ty,
                    encoder: Encoder::new(ty),
                    items: Items::Unread,
                    common,
                });

                self.map.insert(key, request);

                request
            }
        };

        match index {
            true => {
                let items = &mut self.requests[request as usize].items;

                if *items == Items::Unread {
                    *items = Items::Named(Vec::new());
                }
            }
            false => self.uses[request as usize] += 1,
        }

        Ok(())
    }

    fn bit(&mut self, source: Source, at: u32) -> u32 {
        let request = self.push(Request {
            source,
            owner: at,
            ty: Scalar::Word(1),
            encoder: Encoder::new(Scalar::Word(1)),
            items: Items::Unread,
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
                return Err(Error::from(StageFault::SliceEffect).at(span));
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

        self.guards(interp)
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
                return Err(Error::from(StageFault::UnrollTrip(looped.unroll)).at(looped.span));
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
                Err(Error::from(StageFault::TripChanges).at(looped.span))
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
                Step::Cast(builtin) => types::scalar(ty)
                    .ok_or_else(|| Error::from(Fault::Form("stage", "cast to sized type")))
                    .and_then(|ty| {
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
                return Err(Error::from(StageFault::FixedAssertion).at(assertion.span));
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
                Source::Path(taken) => ([u128::from(path == Some(taken as usize)), 0], false),
                Source::Guards(guards) => (
                    [u128::from(self.holds(&checked.guards[range(guards)])?), 0],
                    false,
                ),
                Source::Arms(arms) => {
                    ([u128::from(self.holds(&self.arms[range(arms)])?), 0], false)
                }
                Source::Ran(child) => (
                    [
                        u128::from(self.epochs[child as usize] > self.epochs[at as usize]),
                        0,
                    ],
                    false,
                ),
                Source::Picks { .. } => continue,
            };

            let request = &mut self.requests[index];

            if fresh {
                grown += request.items.take(row, value);
            }

            grown += request.encoder.push(value);
        }

        Ok(grown)
    }

    fn guards(&mut self, interp: &mut Interpreter) -> Result<()> {
        let mut marks = Vec::new();
        for at in 0..self.requests.len() {
            let request = &self.requests[at];

            let Source::Picks { index, count } = request.source else {
                continue;
            };

            let owner = request.owner as usize;

            let Some(trip) = self.trips[owner] else {
                continue;
            };

            let picks = match index {
                NONE => None,
                index => self.requests[index as usize].picks(count),
            };

            marks.clear();
            marks.extend((0..=trip).map(|row| match picks {
                Some(picks) => picks.item(row as usize).is_some(),
                None => row < count,
            }));

            let encoder = &mut self.requests[at].encoder;

            let mut grown = 0;
            for _ in 0..self.runs[owner] {
                for &mark in &marks {
                    grown += encoder.push([u128::from(mark), 0]);
                }
            }

            let span = self.checked.loops[owner].span;

            match u64::try_from(grown) {
                Ok(0) => {}
                Ok(words) => interp.meter.grow(words).map_err(|error| error.at(span))?,
                Err(_) => interp.meter.shrink(grown.unsigned_abs()),
            }
        }

        Ok(())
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

        let keep = matches!(data.op, Op::Returned(_) | Op::Input(_))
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
        let (at, table) = (plan.loop_of[id.index()], plan.table_of[id.index()]);

        let term = id.index() as u32;
        let data = graph.data(id);

        let guarded = kept[id.index()]
            && data.phase == Phase::Witness
            && (data.op == Op::Hint
                || top_stream(graph, plan, id)
                || graph.entry(id, &mut inputs).is_some_and(Entry::checks));

        let read = data.phase == Phase::Fixed
            && at != NONE
            && !matches!(graph.resolve(data.ty), Scalar::Word(1))
            && wants.map.contains_key(&(term, at));

        if !guarded && !read {
            continue;
        }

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

        let guard = Guard {
            term,
            arms,
            request,
        };

        match guarded {
            true => wants.guards.push(guard),
            false => wants.reads.push(guard),
        }
    }

    for id in graph.ids() {
        let (at, data) = (plan.loop_of[id.index()], graph.data(id));
        let stream = kept[id.index()] && data.phase == Phase::Witness && data.op == Op::Stream;

        if !stream || at == NONE || top_stream(graph, plan, id) {
            continue;
        }

        let (rows, args) = (plan.rows(checked, at)?, graph.args(id));

        let index = match args[0] {
            Arg::Term(term) => wants.map.get(&(term.index() as u32, at)).copied(),
            Arg::Const(_) => None,
        };

        let source = Source::Picks {
            index: index.unwrap_or(NONE),
            count: args.len() as u32 - 1,
        };

        let request = wants.bit(source, rows);

        wants.guards.push(Guard {
            term: id.index() as u32,
            arms: (0, 0),
            request,
        });
    }

    Ok(wants)
}

/// Tapes each stream in loop at table top whose items are secret inputs of
/// its own binding at slots in progression, each slot left two readers at
/// most and some input read by taped streams alone. Unmarks every such input.
pub(super) fn tapes(
    checked: &Checked,
    plan: &Plan,
    mut kept: Vec<bool>,
    wants: &Wants,
    requests: &[Request],
) -> (Vec<bool>, Vec<(u32, Strided)>) {
    let graph = &checked.graph;

    let mut reads = vec![0u32; graph.len()];
    for id in graph.ids().filter(|id| kept[id.index()]) {
        let args = graph.args(id);
        match wants.picks(checked, plan, requests, id) {
            Some(picks) => picks
                .items()
                .flatten()
                .for_each(|item| read(&mut reads, args[item as usize + 1])),
            None => args.iter().for_each(|&arg| read(&mut reads, arg)),
        }
    }

    let carried = checked
        .loops
        .iter()
        .flat_map(|looped| [&looped.starts, &looped.nexts, &looped.exit]);

    for &arg in carried.flatten().chain(&checked.args) {
        read(&mut reads, arg);
    }

    let picked = |id: TermId| {
        let args = graph.args(id);

        wants
            .picks(checked, plan, requests, id)
            .into_iter()
            .flat_map(|picks| picks.items().flatten())
            .filter_map(move |item| match args[item as usize + 1] {
                Arg::Term(term) => Some(term),
                Arg::Const(_) => None,
            })
    };

    let mut streams = Vec::new();
    let mut readers = vec![[NONE; 2]; graph.len()];
    let mut streamed = vec![0u32; graph.len()];

    for id in graph.ids() {
        let data = graph.data(id);
        let stream =
            kept[id.index()] && data.phase == Phase::Witness && top_stream(graph, plan, id);

        if !stream {
            continue;
        }

        let Some(picks) = wants.picks(checked, plan, requests, id) else {
            continue;
        };

        let args = graph.args(id);

        let slots = picks.items().map(|item| {
            let Some(item) = item else {
                return Some(None);
            };

            let Arg::Term(term) = args[item as usize + 1] else {
                return None;
            };

            let input = graph.data(term);
            let own = plan.table_of[term.index()] == plan.table_of[id.index()]
                && input.seed.kind == SeedKind::Secret
                && input.span == data.seed.span;

            match input.op {
                Op::Input(slot) if own => Some(Some(slot)),
                _ => None,
            }
        });

        let Some(tape) = progression(slots) else {
            continue;
        };

        for term in picked(id) {
            streamed[term.index()] += 1;

            if let Some(free) = readers[term.index()].iter_mut().find(|at| **at == NONE) {
                *free = streams.len() as u32;
            }
        }

        streams.push((id, tape));
    }

    let fits: Vec<bool> = streams
        .iter()
        .map(|&(id, _)| {
            picked(id).all(|term| match streamed[term.index()] {
                1 => true,
                by => by == 2 && reads[term.index()] == 2,
            })
        })
        .collect();

    let alone = |term: TermId| {
        let by = readers[term.index()]
            .iter()
            .filter(|&&at| at != NONE && fits[at as usize])
            .count();

        reads[term.index()] as usize == by
    };

    let mut strided = Vec::new();
    for (&(id, tape), _) in streams.iter().zip(&fits).filter(|&(_, &fits)| fits) {
        if !picked(id).any(alone) {
            continue;
        }

        for term in picked(id).filter(|&term| alone(term)) {
            kept[term.index()] = false;
        }

        strided.push((id.index() as u32, tape));
    }

    (kept, strided)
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

fn number(value: &Value) -> Result<Limbs> {
    match &value.0 {
        Repr::Word(word) => Ok([u128::from(word.bits()), 0]),
        Repr::Field(field) => Ok(field.flat()),
        Repr::Int(int) => int
            .unsigned()
            .map(|int| [int, 0])
            .ok_or_else(|| Fault::Form("stage", "natural number in every index column").into()),
        _ => Err(Fault::Form("stage", "word or field in every fixed column").into()),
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

fn top_stream(graph: &Graph, plan: &Plan, id: TermId) -> bool {
    let at = plan.loop_of[id.index()];

    graph.data(id).op == Op::Stream && at != NONE && plan.parents[at as usize].is_none()
}

fn read(reads: &mut [u32], arg: Arg) {
    if let Arg::Term(term) = arg {
        reads[term.index()] += 1;
    }
}

fn progression(slots: impl Iterator<Item = Option<Option<u32>>>) -> Option<Strided> {
    let mut tape: Option<Strided> = None;
    for (at, slot) in slots.enumerate() {
        let Some(slot) = slot? else {
            match tape {
                Some(_) => return None,
                None => continue,
            }
        };

        let Some(run) = tape.as_mut() else {
            tape = Some(Strided {
                first: at as u32,
                base: slot,
                stride: 1,
                count: 1,
            });

            continue;
        };

        let step = i64::from(slot) - i64::from(run.base);
        match run.count {
            1 => run.stride = i32::try_from(step).ok().filter(|&stride| stride != 0)?,
            count if step != i64::from(run.stride) * i64::from(count) => return None,
            _ => {}
        }

        run.count += 1;
    }

    tape
}
