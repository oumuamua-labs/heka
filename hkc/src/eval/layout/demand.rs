// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::slice;

use crate::eval::check::EffectKind;
use crate::eval::fault::{Error, Fault, Result};
use crate::eval::layout::{Override, Storage};
use crate::eval::prim::{self, Entry, Input, Need};
use crate::eval::schedule::Schedule;
use crate::eval::stage::{Constant, Rows, Staged, Table, range};
use crate::eval::term::{Arg, Op, Phase, Scalar, SeedKind};

/// Highest degree any root reaches, its gate counted.
const BUDGET: u32 = 3;

pub(super) struct Demand {
    pub(super) entries: Vec<Option<Entry>>,
    pub(super) needs: Vec<Need>,
    pub(super) commits: Vec<bool>,

    /// Nodes read as one column, by `publish`, bus key or public pin.
    pub(super) whole: Vec<bool>,

    /// `=` nodes folded into the one assertion reading them.
    pub(super) asserted: Vec<bool>,

    /// Fixed columns that root or bus gates on, each beside the row
    /// of its owner's block where the gate fires, sorted and distinct.
    pub(super) gates: Vec<(u32, u32)>,

    /// Storage that `^{:store}` names for the node.
    pub(super) stores: Vec<Option<Storage>>,

    /// Nodes whose place the author decided, by override or `commit`.
    pub(super) forced: Vec<bool>,

    /// Fixed columns that index gathers, which take one-hot selectors.
    pub(super) gathered: Vec<bool>,

    readers: Vec<u32>,
    degrees: Vec<u32>,

    /// Stream rows holding each input, counting two for every
    /// stream but one of top-level loop, which runs once.
    streams: Vec<u32>,
}

impl Demand {
    pub(super) fn new(schedule: &Schedule, overrides: &[Override]) -> Result<Self> {
        let staged = schedule.staged();
        let count = staged.nodes().len();

        let mut demand = Self {
            entries: vec![None; count],
            needs: vec![Need::default(); count],
            commits: vec![false; count],
            whole: vec![false; count],
            asserted: vec![false; count],
            gates: Vec::new(),
            stores: vec![None; count],
            forced: vec![false; count],
            gathered: vec![false; staged.columns().len()],
            readers: vec![0; count],
            degrees: vec![0; count],
            streams: vec![0; count],
        };

        for (at, table) in staged.tables().iter().enumerate() {
            demand.lower(staged, table)?;
            demand.count(staged, table);
            demand.read(schedule, at, table);
            demand.pin(staged, table, overrides)?;
            demand.cross(schedule, table);
            demand.budget(staged, table)?;
        }

        demand.gates.sort_unstable();
        demand.gates.dedup();

        Ok(demand)
    }

    fn lower(&mut self, staged: &Staged, table: &Table) -> Result<()> {
        let mut inputs = Vec::new();
        for at in range(table.nodes) {
            let node = &staged.nodes()[at];

            if node.phase != Phase::Witness || !matches!(node.op, Op::Prim(_) | Op::Select) {
                continue;
            }

            let refused = || Error::from(Fault::Lowering(name(node.op))).at(node.span);

            inputs.clear();

            for &arg in &staged.args()[range(node.args)] {
                inputs.push(input(staged, arg).ok_or_else(refused)?);
            }

            self.entries[at] = Some(prim::entry(node.op, node.ty, &inputs).ok_or_else(refused)?);
        }

        Ok(())
    }

    fn count(&mut self, staged: &Staged, table: &Table) {
        let args = staged.args();

        let mut read = |operands: &[Arg]| {
            for &arg in operands {
                if let Arg::Term(term) = arg {
                    self.readers[term.index()] += 1;
                }
            }
        };

        for node in &staged.nodes()[range(table.nodes)] {
            read(&args[range(node.args)]);
        }

        for looped in &staged.loops()[range(table.loops)] {
            for state in &staged.states()[range(looped.states)] {
                read(slice::from_ref(&state.start));
            }

            for path in &staged.paths()[range(looped.paths)] {
                read(&args[range(path.next)]);
            }

            read(&args[range(looped.exit)]);
        }

        for effect in &staged.effects()[range(table.effects)] {
            read(&args[range(effect.args)]);
        }

        for call in &staged.calls()[range(table.calls)] {
            read(&args[range(call.args)]);
        }
    }

    fn read(&mut self, schedule: &Schedule, table_at: usize, table: &Table) {
        let staged = schedule.staged();
        let args = staged.args();

        for (offset, looped) in staged.loops()[range(table.loops)].iter().enumerate() {
            let index = table.loops.0 + offset as u32;

            if looped.parent.is_some() {
                self.gate(looped.rows, schedule.start(index));
            }

            for state in &staged.states()[range(looped.states)] {
                self.needs[state.node as usize].word = true;

                self.take_word(state.start);
            }

            for path in &staged.paths()[range(looped.paths)] {
                self.gate(path.selector, schedule.block(index) - 1);

                for &next in &args[range(path.next)] {
                    self.take_word(next);
                }
            }

            if table_at > 0 && looped.parent.is_none() {
                for &exit in &args[range(looped.exit)] {
                    self.take_whole(exit);
                }
            }
        }

        for effect in &staged.effects()[range(table.effects)] {
            let operands = &args[range(effect.args)];
            match effect.kind {
                EffectKind::Assert => {
                    let row = match operands.first() {
                        Some(&Arg::Term(term)) => schedule.row(term.index() as u32),
                        _ => 0,
                    };

                    self.gate(effect.selector, row);

                    for &arg in operands {
                        self.assert(staged, arg);
                    }
                }
                EffectKind::Publish => {
                    for &arg in operands {
                        self.take_whole(arg);
                    }
                }
            }
        }

        for (offset, call) in staged.calls()[range(table.calls)].iter().enumerate() {
            self.gate(
                call.selector,
                schedule.call_row(table.calls.0 + offset as u32),
            );

            for &arg in &args[range(call.args)] {
                self.take_whole(arg);
            }
        }

        for at in range(table.nodes).rev() {
            let node = &staged.nodes()[at];
            let operands = &args[range(node.args)];
            let need = self.needs[at];

            match (node.op, self.entries[at]) {
                (_, Some(_)) if self.asserted[at] => {
                    for &arg in operands {
                        self.take_word(arg);
                    }
                }
                (_, Some(entry)) => {
                    for (operand, &arg) in operands.iter().take(entry.operands()).enumerate() {
                        if let Arg::Term(term) = arg {
                            join(&mut self.needs[term.index()], entry.reads(operand, need));
                        }
                    }
                }
                (Op::Commit, _) => {
                    for &arg in operands {
                        self.take_word(arg);
                    }
                }
                (Op::Stream, _) => {
                    let looped = schedule
                        .scope(at as u32)
                        .map(|scope| &staged.loops()[scope as usize]);

                    let (rows, reach) = match looped {
                        Some(looped) => {
                            let rows = match looped.parent {
                                Some(_) => 2,
                                None => 1,
                            };

                            (rows, (looped.trip as usize).saturating_add(1))
                        }
                        None => (2, usize::MAX),
                    };

                    for &arg in operands.iter().take(reach) {
                        if let Arg::Term(term) = arg {
                            let element = term.index();
                            match staged.nodes()[element].op {
                                Op::Input => self.streams[element] += rows,
                                _ => self.needs[element].word = true,
                            }
                        }
                    }
                }
                (Op::Gather, _) => {
                    if let Some((&index, elements)) = operands.split_first() {
                        self.take_word(index);

                        if let Arg::Term(term) = index
                            && let Op::Column(column) = staged.nodes()[term.index()].op
                        {
                            self.gathered[column as usize] = true;
                        }

                        for &arg in elements {
                            if let Arg::Term(term) = arg {
                                join(&mut self.needs[term.index()], need);
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        for at in range(table.nodes) {
            let node = &staged.nodes()[at];
            let op = node.op;

            if op == Op::Input && self.streams[at] > 0 && !self.streamed_only(staged, at) {
                self.needs[at].word = true;
            }

            let carries = op == Op::Stream
                && args[range(node.args)].iter().any(|&arg| match arg {
                    Arg::Term(term) => {
                        let leaf = term.index();

                        public_leaf(staged, leaf) && self.streamed_only(staged, leaf)
                    }
                    Arg::Const(_) => false,
                });

            let public = public_leaf(staged, at) && !self.streamed_only(staged, at);

            if (table_at > 0 && op == Op::Input) || public || carries {
                self.needs[at].word = true;
                self.whole[at] = true;
            }

            let read = self.needs[at] != Need::default() || self.whole[at];

            let bits =
                self.entries[at].is_some_and(|entry| self.needs[at].bits && !entry.gives().bits);

            self.commits[at] |= match op {
                Op::State | Op::Returned(_) | Op::Commit => true,
                Op::Input | Op::Stream | Op::Hint => read,
                Op::Prim(_) | Op::Select => self.whole[at] || bits,
                Op::Gather => self.whole[at],
                _ => false,
            };

            self.forced[at] = op == Op::Commit;
        }
    }

    fn pin(&mut self, staged: &Staged, table: &Table, overrides: &[Override]) -> Result<()> {
        for at in range(table.nodes) {
            let node = &staged.nodes()[at];

            let pin = match node.op {
                Op::Input | Op::State if !self.streamed_only(staged, at) => {
                    overrides.iter().find(|pin| pin.binding == node.span)
                }
                Op::Stream => self.stream_pin(staged, at, overrides)?,
                _ => None,
            };

            let Some(pin) = pin else {
                continue;
            };

            if let Some((views, span)) = pin.views {
                let need = self.needs[at];

                let missing = match (need.word && !views.word, need.bits && !views.bits) {
                    (true, _) => {
                        Some("`:word`, which readers, loop transitions, pins and buses take")
                    }
                    (_, true) => Some("`:bits`, which readers take"),
                    _ => None,
                };

                if let Some(expects) = missing {
                    return Err(Error::from(Fault::Form(":views", expects)).at(span));
                }

                self.needs[at] = views;
            }

            if let Some((store, span)) = pin.store {
                let width = match node.ty {
                    Scalar::Word(width) => u32::from(width),
                    Scalar::Field(tower) => tower.bits(),
                    Scalar::Int(_) => 0,
                };

                let bits = self.needs[at].bits;

                let refused = match store.bits() {
                    held if held < width => Some("column as wide as its value or wider"),
                    held if held > width && !bits => {
                        Some("`:bits` in `:views` where wider than its value")
                    }
                    _ if store == Storage::B128 && bits => {
                        Some("b8 to b64 where read through bits")
                    }
                    _ => None,
                };

                if let Some(expects) = refused {
                    return Err(Error::from(Fault::Form(":store", expects)).at(span));
                }

                self.stores[at] = Some(store);
            }

            self.commits[at] = true;
            self.forced[at] = true;
        }

        Ok(())
    }

    fn cross(&mut self, schedule: &Schedule, table: &Table) {
        let staged = schedule.staged();
        let args = staged.args();

        let mut readers = Vec::new();

        for at in range(table.nodes) {
            let node = &staged.nodes()[at];
            let (scope, row) = (schedule.scope(at as u32), schedule.row(at as u32));
            let operands = &args[range(node.args)];

            let Some(stream) = scope.filter(|_| node.op == Op::Stream) else {
                readers.extend(operands.iter().map(|&arg| ((scope, row), arg)));

                continue;
            };

            let looped = &staged.loops()[stream as usize];
            let (start, block) = (schedule.start(stream), schedule.block(stream));

            // Staging aligns stream: iteration k of its loop reads element k
            for (iteration, &arg) in (0..=looped.trip).zip(operands) {
                let inside = match arg {
                    Arg::Term(term) => schedule.ready_in(term.index() as u32, scope).is_some(),
                    Arg::Const(_) => false,
                };

                let read = start
                    .saturating_add(iteration.saturating_mul(block))
                    .saturating_add(row);

                let reader = match inside {
                    true => (scope, row),
                    false => (looped.parent, read),
                };

                readers.push((reader, arg));
            }
        }

        for (offset, looped) in staged.loops()[range(table.loops)].iter().enumerate() {
            let index = table.loops.0 + offset as u32;
            let last = (Some(index), schedule.block(index) - 1);
            let opening = (looped.parent, schedule.start(index));

            for path in &staged.paths()[range(looped.paths)] {
                readers.extend(args[range(path.next)].iter().map(|&arg| (last, arg)));
            }

            let states = &staged.states()[range(looped.states)];

            readers.extend(args[range(looped.exit)].iter().map(|&arg| (last, arg)));
            readers.extend(states.iter().map(|state| (opening, state.start)));
        }

        for (offset, call) in staged.calls()[range(table.calls)].iter().enumerate() {
            let site = (call.owner, schedule.call_row(table.calls.0 + offset as u32));

            readers.extend(args[range(call.args)].iter().map(|&arg| (site, arg)));
        }

        for ((scope, row), arg) in readers {
            let Arg::Term(term) = arg else {
                continue;
            };

            let operand = term.index();

            if !range(table.nodes).contains(&operand)
                || staged.nodes()[operand].phase != Phase::Witness
                || self.streamed_only(staged, operand)
            {
                continue;
            }

            let ready = schedule.ready_in(operand as u32, scope);

            self.commits[operand] |= ready.is_none_or(|ready| ready != row);
        }
    }

    fn budget(&mut self, staged: &Staged, table: &Table) -> Result<()> {
        let args = staged.args();

        let mut operands = Vec::new();
        loop {
            let mut added = false;
            for at in range(table.nodes) {
                let node = &staged.nodes()[at];
                let inputs = &args[range(node.args)];
                let miscounted = || Error::from(Fault::Miscount(name(node.op))).at(node.span);

                let degree = match (self.entries[at], node.op) {
                    (Some(_), _) if self.asserted[at] => inputs
                        .iter()
                        .map(|&arg| self.degree(arg))
                        .max()
                        .unwrap_or(0),
                    (Some(entry), _) => {
                        let inputs = inputs.get(..entry.operands()).ok_or_else(miscounted)?;

                        operands.clear();
                        operands.extend(inputs.iter().map(|&arg| self.degree(arg)));

                        let declared = entry.degree(&operands).map_err(|_| miscounted())?;
                        let over = declared.constraints > BUDGET
                            || (self.commits[at] && declared.result > BUDGET);

                        if over && let Some(heaviest) = self.heaviest(inputs) {
                            let deepest = self.split(staged, heaviest);

                            self.commits[deepest] = true;
                            added = true;
                        }

                        match self.commits[at] {
                            true => 1,
                            false => declared.result,
                        }
                    }
                    (None, Op::Gather) => {
                        let elements = inputs.get(1..).unwrap_or_default();
                        let highest = elements.iter().map(|&arg| self.degree(arg)).max();
                        let degree = 1 + highest.unwrap_or(0);

                        if self.commits[at]
                            && degree > BUDGET
                            && let Some(heaviest) = self.heaviest(elements)
                        {
                            let deepest = self.split(staged, heaviest);

                            self.commits[deepest] = true;
                            added = true;
                        }

                        match self.commits[at] {
                            true => 1,
                            false => degree,
                        }
                    }
                    (None, Op::Commit) => {
                        for &arg in inputs {
                            let Arg::Term(term) = arg else {
                                continue;
                            };

                            let value = term.index();
                            let operands = &args[range(staged.nodes()[value].args)];

                            let split = self
                                .heaviest(operands)
                                .or((!self.commits[value]).then_some(value));

                            if self.degree(arg) > BUDGET
                                && let Some(heaviest) = split
                            {
                                let deepest = self.split(staged, heaviest);

                                self.commits[deepest] = true;
                                added = true;
                            }
                        }

                        1
                    }
                    _ => 1,
                };

                self.degrees[at] = degree;
            }

            for looped in &staged.loops()[range(table.loops)] {
                for path in &staged.paths()[range(looped.paths)] {
                    let gate = u32::from(matches!(path.selector, Rows::Marked(_)));
                    for &next in &args[range(path.next)] {
                        added |= self.fit(staged, next, gate);
                    }
                }

                for state in &staged.states()[range(looped.states)] {
                    added |= self.fit(staged, state.start, 1);
                }
            }

            for effect in &staged.effects()[range(table.effects)] {
                if matches!(effect.kind, EffectKind::Assert) {
                    let gate = u32::from(matches!(effect.selector, Rows::Marked(_)));
                    for &arg in &args[range(effect.args)] {
                        added |= self.fit(staged, arg, gate);
                    }
                }
            }

            if !added {
                return Ok(());
            }
        }
    }

    /// Whether input `at` is read through one stream row alone,
    /// that row then holding it with no column of its own.
    fn streamed_only(&self, staged: &Staged, at: usize) -> bool {
        let input = staged.nodes()[at].op == Op::Input;

        input && self.streams[at] == 1 && self.needs[at] == Need::default()
    }

    /// Override of stream `at` whose elements all are leaves of
    /// one pinned binding, refusing pin whose leaf this stream
    /// holds among other values with no column of its own.
    fn stream_pin<'a>(
        &self,
        staged: &Staged,
        at: usize,
        overrides: &'a [Override],
    ) -> Result<Option<&'a Override>> {
        let elements = &staged.args()[range(staged.nodes()[at].args)];

        let pinned = |arg: Arg| leaf_pin(staged, arg, overrides);

        let lead = elements.first().and_then(|&arg| pinned(arg));

        if lead.is_some() && elements.iter().all(|&arg| pinned(arg) == lead) {
            return Ok(lead);
        }

        let lone = elements.iter().find_map(|&arg| match arg {
            Arg::Term(term) if self.streamed_only(staged, term.index()) => pinned(arg),
            _ => None,
        });

        match lone {
            Some(pin) => {
                let fault = Fault::Form(pin.key, "stream that reads its binding alone");
                Err(Error::from(fault).at(pin.at))
            }
            None => Ok(None),
        }
    }

    fn take_word(&mut self, arg: Arg) {
        if let Arg::Term(term) = arg {
            self.needs[term.index()].word = true;
        }
    }

    fn take_whole(&mut self, arg: Arg) {
        if let Arg::Term(term) = arg {
            self.needs[term.index()].word = true;
            self.whole[term.index()] = true;
        }
    }

    fn gate(&mut self, rows: Rows, row: u32) {
        if let Rows::Marked(column) = rows {
            self.gates.push((column, row));
        }
    }

    /// Folds `=` into the assertion of `arg` when nothing else reads it, the
    /// assertion then holding its operands' sum at zero with no cell committed.
    fn assert(&mut self, staged: &Staged, arg: Arg) {
        if let Arg::Term(term) = arg {
            let at = term.index();
            let equal = matches!(staged.nodes()[at].op, Op::Prim("="));

            self.asserted[at] = equal && self.entries[at].is_some() && self.readers[at] == 1;
        }

        self.take_word(arg);
    }

    /// Commits the node `split` finds from `arg`, or from the
    /// heavier operand of folded `=`, when the root reading `arg`
    /// passes the budget with `gate` added for its selector.
    fn fit(&mut self, staged: &Staged, arg: Arg, gate: u32) -> bool {
        let Arg::Term(term) = arg else {
            return false;
        };

        let at = term.index();

        if gate + self.degree(arg).max(1) <= BUDGET {
            return false;
        }

        let heaviest = match self.asserted[at] {
            true => self.heaviest(&staged.args()[range(staged.nodes()[at].args)]),
            false => (!self.commits[at]).then_some(at),
        };

        match heaviest {
            Some(heaviest) => {
                let deepest = self.split(staged, heaviest);
                self.commits[deepest] = true;

                true
            }
            None => false,
        }
    }

    fn degree(&self, arg: Arg) -> u32 {
        match arg {
            Arg::Const(_) => 0,
            Arg::Term(term) => match self.commits[term.index()] {
                true => 1,
                false => self.degrees[term.index()],
            },
        }
    }

    /// The uncommitted operand among `inputs` of highest degree above 1,
    /// the one whose column lowers its reader's degree the most.
    fn heaviest(&self, inputs: &[Arg]) -> Option<usize> {
        inputs
            .iter()
            .filter_map(|&arg| match arg {
                Arg::Term(term) if !self.commits[term.index()] => Some(term.index()),
                _ => None,
            })
            .filter(|&at| self.degrees[at] > 1)
            .max_by_key(|&at| self.degrees[at])
    }

    /// First node down the heaviest path from `at` whose own degree
    /// fits the budget, the column there lowering every root above it.
    fn split(&self, staged: &Staged, mut at: usize) -> usize {
        while self.degrees[at] > BUDGET
            && let Some(heavier) = self.heaviest(&staged.args()[range(staged.nodes()[at].args)])
        {
            at = heavier;
        }

        at
    }
}

fn input(staged: &Staged, arg: Arg) -> Option<Input> {
    match arg {
        Arg::Term(term) => Some(Input::Term(staged.nodes()[term.index()].ty)),
        Arg::Const(at) => match staged.consts()[at as usize] {
            Constant::Int(value) => value.unsigned().map(Input::Int),
            Constant::Word(word) => Some(Input::Constant(Scalar::Word(word.width()))),
            Constant::Field(field) => Some(Input::Constant(Scalar::Field(field.tower()))),
        },
    }
}

fn leaf_pin<'a>(staged: &Staged, arg: Arg, overrides: &'a [Override]) -> Option<&'a Override> {
    let Arg::Term(term) = arg else {
        return None;
    };

    let leaf = &staged.nodes()[term.index()];

    match leaf.op {
        Op::Input => overrides.iter().find(|pin| pin.binding == leaf.span),
        _ => None,
    }
}

fn public_leaf(staged: &Staged, at: usize) -> bool {
    let node = &staged.nodes()[at];

    node.op == Op::Input && node.seed.kind == SeedKind::Public
}

fn name(op: Op) -> &'static str {
    match op {
        Op::Prim(name) => name,
        _ => "if",
    }
}

fn join(need: &mut Need, other: Need) {
    need.word |= other.word;
    need.bits |= other.bits;
}
