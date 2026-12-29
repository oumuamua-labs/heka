// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::collections::HashMap;
use std::hash::{BuildHasher, RandomState};
use std::{iter, slice};

use heka_rt::kernel::Cell;
use heka_rt::shape::range;

use crate::eval::assembly::rows::Grid;
use crate::eval::check::{EffectKind, Protocol};
use crate::eval::fault::{Error, Fault, Result};
use crate::eval::layout::fault::LayoutFault;
use crate::eval::layout::{
    BUDGET, Band, Blocks, Budget, Gate, Gates, Lives, Override, Ports, Selection, Start, Storage,
    TERMS_PER_CELL, bind, entry_fault, form,
};
use crate::eval::prim::{self, Entry, Faces, Gating, Input, Need, Out, Roots, TermCount, Terms};
use crate::eval::schedule::Schedule;
use crate::eval::stage::{Constant, Rows, Staged, Table};
use crate::eval::term::{Arg, Op, Phase, Scalar, SeedKind, TermId};

pub(super) struct Demand {
    pub(super) entries: Vec<Option<Entry>>,

    pub(super) needs: Vec<Need>,
    pub(super) commits: Vec<bool>,

    /// Nodes read as one column, by `publish`, bus key or public pin.
    pub(super) whole: Vec<bool>,

    /// `=` nodes folded into the one assertion reading them.
    pub(super) asserted: Vec<bool>,

    /// Storage that `^{:store}` names for the node.
    pub(super) stores: Vec<Option<Storage>>,

    /// Nodes whose place the author decided, by override or `commit`.
    pub(super) forced: Vec<bool>,

    /// Fixed columns that index gathers, which take one-hot selectors.
    pub(super) gathered: Vec<bool>,

    pub(super) selection: Selection,
    pub(super) degrees: Vec<u32>,

    /// Nodes read on later row than their own.
    pub(super) crosses: Vec<bool>,

    /// Nodes committed for the terms the cut saves their readers.
    pub(super) cuts: Vec<bool>,

    readers: Vec<u32>,

    /// Reads that copy each node into a root,
    /// hints and loop exits copying nothing.
    copies: Vec<u32>,

    /// Distributed form of each node's word face and of its widest bit.
    terms: Vec<(Terms, Terms)>,

    /// Stream rows holding each input, counting two for every
    /// stream but one of top-level loop, which runs once.
    streams: Vec<u32>,

    /// Inputs of `:pair` table no override names that only the seed
    /// of its top-loop state reads, held by that state's opening cells.
    opened: Vec<bool>,

    /// Degrees of each node's own roots before their gates.
    bases: Vec<Bases>,

    /// Last row of its own scope's block that reads each node.
    reach: Vec<u32>,

    /// Rows of outer scope that carry node after its loop ends,
    /// as node, scope, row where the loop ends and last reader's row.
    beyond: Vec<(u32, Option<u32>, u32, u32)>,
}

impl Demand {
    pub(super) fn new(
        schedule: &Schedule,
        overrides: &[Override],
        budgets: &[Budget],
    ) -> Result<Self> {
        let staged = schedule.staged();
        let count = staged.nodes().len();

        let mut demand = Self {
            entries: vec![None; count],
            needs: vec![Need::default(); count],
            commits: vec![false; count],
            whole: vec![false; count],
            asserted: vec![false; count],
            stores: vec![None; count],
            forced: vec![false; count],
            gathered: vec![false; staged.columns().len()],
            selection: Selection::default(),
            readers: vec![0; count],
            copies: vec![0; count],
            degrees: vec![0; count],
            streams: vec![0; count],
            opened: vec![false; count],
            bases: vec![Bases::default(); count],
            crosses: vec![false; count],
            cuts: vec![false; count],
            terms: vec![(Terms::CELL, Terms::CELL); count],
            reach: (0..count as u32).map(|at| schedule.row(at)).collect(),
            beyond: Vec::new(),
        };

        (demand.selection.binds, demand.selection.links) = bind::plan(schedule)?;

        let mut selected = vec![None; demand.selection.binds.len()];

        for (at, table) in staged.tables().iter().enumerate() {
            let worth = budgets
                .iter()
                .find(|budget| budget.var == table.var)
                .and_then(|budget| budget.terms)
                .unwrap_or(TERMS_PER_CELL);

            demand.lower(staged, table)?;
            demand.count(staged, table);
            demand.read(schedule, at, table, overrides);
            demand.pin(staged, table, overrides)?;
            demand.cross(schedule, at, table)?;
            demand.budget(staged, table, worth)?;
            demand.widen(staged, table);
            demand.view(staged, table);
            demand.select(schedule, at, table, &mut selected)?;
        }

        demand.selection.bound = demand
            .selection
            .binds
            .iter()
            .zip(selected)
            .map(|(bind, selector)| {
                selector.ok_or_else(|| {
                    let span = staged.nodes()[bind.node as usize].span;

                    Error::from(LayoutFault::Unselected).at(span)
                })
            })
            .collect::<Result<_>>()?;

        Ok(demand)
    }

    fn lower(&mut self, staged: &Staged, table: &Table) -> Result<()> {
        let mut inputs = Vec::new();
        for at in range(table.nodes) {
            let node = &staged.nodes()[at];

            let op = match node.op {
                _ if node.phase != Phase::Witness => continue,
                Op::Prim(_) | Op::Select => node.op,
                _ => continue,
            };

            let refused = || Error::from(LayoutFault::Lowering(form(op))).at(node.span);

            inputs.clear();

            for &arg in &staged.args()[range(node.args)] {
                inputs.push(input(staged, arg).ok_or_else(refused)?);
            }

            let entry = prim::entry(op, node.ty, &inputs).ok_or_else(refused)?;

            self.entries[at] = Some(entry);
        }

        Ok(())
    }

    fn count(&mut self, staged: &Staged, table: &Table) {
        let args = staged.args();

        let mut read = |operands: &[Arg], copied: bool| {
            for &arg in operands {
                if let Arg::Term(term) = arg {
                    self.readers[term.index()] += 1;
                    self.copies[term.index()] += u32::from(copied);
                }
            }
        };

        for node in &staged.nodes()[range(table.nodes)] {
            let copied = node.op != Op::Hint;
            read(&args[range(node.args)], copied);
        }

        for looped in &staged.loops()[range(table.loops)] {
            for state in &staged.states()[range(looped.states)] {
                read(slice::from_ref(&state.start), true);
            }

            for path in &staged.paths()[range(looped.paths)] {
                read(&args[range(path.next)], true);
            }

            read(&args[range(looped.exit)], false);
        }

        for effect in &staged.effects()[range(table.effects)] {
            read(&args[range(effect.args)], true);
        }

        for call in &staged.calls()[range(table.calls)] {
            read(&args[range(call.args)], true);
        }
    }

    fn read(
        &mut self,
        schedule: &Schedule,
        table_at: usize,
        table: &Table,
        overrides: &[Override],
    ) {
        let staged = schedule.staged();
        let args = staged.args();

        for looped in &staged.loops()[range(table.loops)] {
            for state in &staged.states()[range(looped.states)] {
                self.needs[state.node as usize].word = true;

                match state.start {
                    Arg::Term(term)
                        if table.protocol == Protocol::Pair
                            && looped.parent.is_none()
                            && matches!(staged.nodes()[term.index()].op, Op::Input(_))
                            && self.readers[term.index()] == 1
                            && leaf_pin(staged, state.start, overrides).is_none() =>
                    {
                        self.opened[term.index()] = true;
                    }
                    start => self.take_word(start),
                }
            }

            for path in &staged.paths()[range(looped.paths)] {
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

        for call in &staged.calls()[range(table.calls)] {
            for (at, &arg) in args[range(call.args)].iter().enumerate() {
                if schedule.keyed(call.table, at) {
                    self.take_whole(arg);
                }
            }

            for result in range(call.results) {
                self.needs[result].word = true;
                self.whole[result] = true;
            }
        }

        if table_at > 0 {
            for &result in &args[range(table.results)] {
                self.take_whole(result);
            }
        }

        for at in 0..self.selection.binds.len() {
            let bind = self.selection.binds[at];

            if bind.table as usize == table_at {
                self.needs[bind.cell as usize].word = true;
                self.whole[bind.cell as usize] = true;
            }
        }

        self.stream(schedule, table);
        self.spread(staged, table);

        let keyed = table_at > 0 && table.protocol == Protocol::Args;

        for at in range(table.nodes) {
            let node = &staged.nodes()[at];
            let op = node.op;

            if matches!(op, Op::Input(_)) && self.streams[at] > 0 && !self.streamed_only(staged, at)
            {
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

            if (keyed && matches!(op, Op::Input(_))) || public || carries {
                self.needs[at].word = true;
                self.whole[at] = true;
            }

            let read = self.needs[at] != Need::default() || self.whole[at];
            let bits = self.ungiven_bits(at);

            self.commits[at] |= match op {
                Op::State | Op::Returned(_) | Op::Commit => true,
                Op::Input(_) | Op::Stream | Op::Hint => read,
                Op::Prim(_) | Op::Select => self.whole[at] || bits,
                Op::Gather => self.whole[at],
                _ => false,
            };

            self.forced[at] = op == Op::Commit;
        }
    }

    fn stream(&mut self, schedule: &Schedule, table: &Table) {
        let staged = schedule.staged();

        for at in range(table.nodes) {
            let node = &staged.nodes()[at];

            if node.op != Op::Stream {
                continue;
            }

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

            let guard = staged.guard(at as u32);
            let elements = staged.args()[range(node.args)].iter().enumerate();

            for (k, &arg) in elements.take(reach) {
                if !staged.marks(guard, k as u32) {
                    continue;
                }

                if let Arg::Term(term) = arg {
                    let element = term.index();
                    match staged.nodes()[element].op {
                        Op::Input(_) => self.streams[element] += rows,
                        _ => self.needs[element].word = true,
                    }
                }
            }
        }
    }

    fn spread(&mut self, staged: &Staged, table: &Table) {
        let args = staged.args();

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
    }

    /// Gives bit faces to each uncommitted value of degree above 1 that
    /// a path passes to a state read through bits, for its transition
    /// to hold bit by bit, committing each field op that then needs bits.
    fn widen(&mut self, staged: &Staged, table: &Table) {
        let args = staged.args();

        let mut wider = false;
        for looped in &staged.loops()[range(table.loops)] {
            let states = &staged.states()[range(looped.states)];

            for path in &staged.paths()[range(looped.paths)] {
                for (state, &next) in states.iter().zip(&args[range(path.next)]) {
                    let Arg::Term(term) = next else {
                        continue;
                    };

                    let value = term.index();
                    let gives = self.entries[value].is_some_and(|entry| entry.gives().bits);
                    let heavy = !self.commits[value] && self.degrees[value] > 1;
                    let read = self.needs[state.node as usize].bits;

                    if gives && heavy && read && !self.needs[value].bits {
                        self.needs[value].bits = true;
                        wider = true;
                    }
                }
            }
        }

        if !wider {
            return;
        }

        self.spread(staged, table);

        for at in range(table.nodes) {
            if self.ungiven_bits(at) && !self.commits[at] {
                self.commits[at] = true;
                self.degrees[at] = 1;
            }
        }
    }

    fn ungiven_bits(&self, at: usize) -> bool {
        self.entries[at].is_some_and(|entry| self.needs[at].bits && !entry.gives().bits)
    }

    fn pin(&mut self, staged: &Staged, table: &Table, overrides: &[Override]) -> Result<()> {
        for at in range(table.nodes) {
            let node = &staged.nodes()[at];

            let pin = match node.op {
                Op::Input(_) | Op::State if !self.streamed_only(staged, at) => {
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

    fn cross(&mut self, schedule: &Schedule, table_at: usize, table: &Table) -> Result<()> {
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
            let guard = staged.guard(at as u32);

            // Staging aligns stream: iteration k of its loop reads element k
            for (iteration, &arg) in (0..=looped.trip).zip(operands) {
                if !staged.marks(guard, iteration) {
                    continue;
                }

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

            let keyed = args[range(call.args)]
                .iter()
                .enumerate()
                .filter(|&(at, _)| schedule.keyed(call.table, at));

            readers.extend(keyed.map(|(_, &arg)| (site, arg)));
        }

        if table_at > 0 && table.protocol == Protocol::Args {
            let (inputs, results) = answers(schedule, table);

            if let Some(row) = inputs {
                for at in range(table.nodes) {
                    let keyed = matches!(staged.nodes()[at].op, Op::Input(_))
                        && !schedule.by_tape(at as u32);

                    if keyed {
                        readers.push(((None, row), Arg::Term(TermId::new(at as u32))));
                    }
                }
            }

            if let Some(row) = results {
                readers.extend(
                    args[range(table.results)]
                        .iter()
                        .map(|&arg| ((None, row), arg)),
                );
            }
        }

        for effect in &staged.effects()[range(table.effects)] {
            for &arg in &args[range(effect.args)] {
                let Arg::Term(term) = arg else {
                    continue;
                };

                let reader = match effect.kind {
                    EffectKind::Assert => "assert",
                    EffectKind::Publish => "publish",
                };

                let row = schedule
                    .ready_in(term.index() as u32, effect.owner)
                    .ok_or_else(|| Error::from(LayoutFault::Unready(reader)).at(effect.span))?;

                readers.push(((effect.owner, row), arg));
            }
        }

        for ((scope, row), arg) in readers {
            let Arg::Term(term) = arg else {
                continue;
            };

            let operand = term.index();

            if !range(table.nodes).contains(&operand)
                || staged.nodes()[operand].phase != Phase::Witness
                || self.streamed_only(staged, operand)
                || self.opened[operand]
            {
                continue;
            }

            let ready = schedule.ready_in(operand as u32, scope);

            if ready.is_none_or(|ready| ready != row) {
                self.commits[operand] = true;
                self.crosses[operand] = true;
                self.asserted[operand] = false;

                self.carry(schedule, operand as u32, (scope, row), ready);
            }
        }

        Ok(())
    }

    fn carry(
        &mut self,
        schedule: &Schedule,
        node: u32,
        (scope, row): (Option<u32>, u32),
        ready: Option<u32>,
    ) {
        let loops = schedule.staged().loops();
        let own = schedule.scope(node);
        let at = node as usize;

        if scope == own {
            self.reach[at] = self.reach[at].max(row);

            return;
        }

        if let (Some(_), Some(mut inner)) = (ready, own) {
            self.reach[at] = schedule.block(inner) - 1;

            loop {
                let outer = loops[inner as usize].parent;
                let end = schedule.start(inner) + schedule.run_rows(inner) - 1;

                if outer == scope {
                    self.beyond.push((node, outer, end, row));

                    return;
                }

                let Some(next) = outer else {
                    return;
                };

                self.beyond
                    .push((node, outer, end, schedule.block(next) - 1));

                inner = next;
            }
        }

        let mut reader = scope;
        while let Some(looped) = reader {
            let parent = loops[looped as usize].parent;

            if parent == own {
                let end = schedule.start(looped) + schedule.run_rows(looped) - 1;
                self.reach[at] = self.reach[at].max(end);

                return;
            }

            reader = parent;
        }
    }

    fn budget(&mut self, staged: &Staged, table: &Table, worth: u32) -> Result<()> {
        let args = staged.args();

        let mut operands = Vec::new();
        let mut scratch = Scratch::default();

        loop {
            let mut added = false;
            for at in range(table.nodes) {
                let node = &staged.nodes()[at];
                let inputs = &args[range(node.args)];

                let miscounted = || Error::from(LayoutFault::Miscount(form(node.op))).at(node.span);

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
                        let gated = u32::from(self.crosses[at]);

                        self.bases[at] = Bases {
                            constraints: declared.constraints,
                            checks: match entry.checks() {
                                true => declared.checks,
                                false => 0,
                            },
                            defines: match self.commits[at] {
                                true => declared.result.max(1),
                                false => 0,
                            },
                        };

                        let over = declared.constraints > BUDGET
                            || (entry.checks() && declared.checks + 1 > BUDGET)
                            || (self.commits[at] && declared.result.max(1) + gated > BUDGET);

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

                        self.bases[at] = Bases {
                            defines: match self.commits[at] {
                                true => degree,
                                false => 0,
                            },
                            ..Bases::default()
                        };

                        if self.commits[at]
                            && degree + u32::from(self.crosses[at]) > BUDGET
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
                        let mut defines = 0;
                        for &arg in inputs {
                            let Arg::Term(term) = arg else {
                                continue;
                            };

                            let value = term.index();
                            let operands = &args[range(staged.nodes()[value].args)];

                            let split = self
                                .heaviest(operands)
                                .or((!self.commits[value]).then_some(value));

                            defines = defines.max(self.degree(arg));

                            if self.degree(arg) + u32::from(self.crosses[at]) > BUDGET
                                && let Some(heaviest) = split
                            {
                                let deepest = self.split(staged, heaviest);
                                self.commits[deepest] = true;
                                added = true;
                            }
                        }

                        self.bases[at] = Bases {
                            defines,
                            ..Bases::default()
                        };

                        1
                    }
                    _ => 1,
                };

                self.degrees[at] = degree;

                let folded = self.folded(staged, at, &mut scratch)?;
                self.terms[at] = (folded.word, folded.bit);

                if self.saves(at, folded) > u64::from(worth) {
                    self.commits[at] = true;
                    self.cuts[at] = true;

                    added = true;
                }
            }

            for looped in &staged.loops()[range(table.loops)] {
                for path in &staged.paths()[range(looped.paths)] {
                    for &next in &args[range(path.next)] {
                        added |= self.fit(staged, next, 1);
                    }
                }

                for state in &staged.states()[range(looped.states)] {
                    added |= self.fit(staged, state.start, 1);
                }
            }

            for effect in &staged.effects()[range(table.effects)] {
                if matches!(effect.kind, EffectKind::Assert) {
                    for &arg in &args[range(effect.args)] {
                        added |= self.fit(staged, arg, 1);
                    }
                }
            }

            for at in range(table.nodes) {
                let node = &staged.nodes()[at];

                if node.op == Op::Stream && self.commits[at] {
                    for &arg in &args[range(node.args)] {
                        added |= self.fit(staged, arg, 1);
                    }
                }
            }

            if !added {
                return Ok(());
            }
        }
    }

    /// Leaves uncommitted each published or bus-keyed `(bit x k)` read on its
    /// own row whose `x` commits its bits: each reader takes the bit column of `x`.
    fn view(&mut self, staged: &Staged, table: &Table) {
        let args = staged.args();
        for at in range(table.nodes) {
            let node = &staged.nodes()[at];

            let viewed = match args[range(node.args)].first() {
                Some(&Arg::Term(term)) => {
                    let value = term.index();

                    self.commits[value] && self.needs[value].bits
                }
                _ => false,
            };

            if node.op == Op::Prim("bit") && self.whole[at] && !self.crosses[at] && viewed {
                self.commits[at] = false;
            }
        }
    }

    fn select(
        &mut self,
        schedule: &Schedule,
        table_at: usize,
        table: &Table,
        selected: &mut [Option<u32>],
    ) -> Result<()> {
        let staged = schedule.staged();
        let args = staged.args();
        let height = schedule.height(table_at);
        let through = through(schedule, table_at, table);

        let first = self.selection.selectors.len() as u32;

        let mut cover = Cover::new(schedule, table_at);
        let mut peak = 0;

        self.beyond.sort_unstable();

        for at in range(table.loops) {
            let looped = &staged.loops()[at];
            let index = at as u32;
            let last = schedule.block(index) - 1;

            for path in &staged.paths()[range(looped.paths)] {
                let band = match through == Some(index) {
                    true => Band {
                        scope: None,
                        rows: Rows::Every,
                        from: 0,
                        to: height.height - 2,
                    },
                    false => Band {
                        scope: Some(index),
                        rows: path.selector,
                        from: last,
                        to: last,
                    },
                };

                let gate = cover.gate(&mut self.selection, &[band])?;

                self.selection.paths.push(gate);

                for &next in &args[range(path.next)] {
                    peak = peak.max(gated(self.degree(next).max(1), gate));
                }
            }

            let once = table_at == 0 && looped.parent.is_none();

            let mut seeds = 0;
            for state in &staged.states()[range(looped.states)] {
                let start = match state.start {
                    Arg::Const(_) if once => Start::Bound,
                    Arg::Term(term) if self.opened[term.index()] => Start::Opened,
                    _ => Start::Seed,
                };

                if start == Start::Seed {
                    seeds = seeds.max(self.degree(state.start).max(1));
                }

                self.selection.starts.push(start);
            }

            let start = schedule.start(index);
            let opening = Band {
                scope: looped.parent,
                rows: looped.rows,
                from: start,
                to: start,
            };

            let gate = match seeds > 0 {
                true => cover.gate(&mut self.selection, &[opening])?,
                false => Gate::Never,
            };

            peak = peak.max(gated(seeds, gate));

            self.selection.openings.push(gate);
        }

        let mut published = Vec::new();
        for effect in &staged.effects()[range(table.effects)] {
            if matches!(effect.kind, EffectKind::Publish) {
                let ready = args[range(effect.args)]
                    .iter()
                    .filter_map(|&arg| match arg {
                        Arg::Term(leaf) => schedule.ready_in(leaf.index() as u32, effect.owner),
                        Arg::Const(_) => None,
                    });

                published.extend(ready.map(|row| Band {
                    scope: effect.owner,
                    rows: effect.selector,
                    from: row,
                    to: row,
                }));
            }

            let gate = match (effect.kind, args[range(effect.args)].first()) {
                (EffectKind::Assert, Some(&Arg::Term(term))) => {
                    let row = schedule
                        .ready_in(term.index() as u32, effect.owner)
                        .ok_or_else(|| {
                            Error::from(LayoutFault::Unready("assert")).at(effect.span)
                        })?;

                    let band = Band {
                        scope: effect.owner,
                        rows: effect.selector,
                        from: row,
                        to: row,
                    };

                    cover.gate(&mut self.selection, &[band])?
                }
                _ => Gate::Never,
            };

            for &arg in &args[range(effect.args)] {
                peak = peak.max(gated(self.degree(arg).max(1), gate));
            }

            self.selection.effects.push(gate);
        }

        for at in range(table.calls) {
            let call = &staged.calls()[at];
            let row = schedule.call_row(at as u32);

            let band = Band {
                scope: call.owner,
                rows: call.selector,
                from: row,
                to: row,
            };

            let gate = cover.gate(&mut self.selection, &[band])?;
            self.selection.calls.push(gate);

            let ports = match staged.tables()[call.table as usize].protocol {
                Protocol::Args => {
                    let keyed = (0..call.args.1 as usize).any(|at| schedule.keyed(call.table, at));

                    let args = match keyed {
                        true => cover.port(&mut self.selection, &[band])?,
                        false => None,
                    };

                    let ret = match call.results.1 {
                        0 => None,
                        _ => {
                            let row = schedule.row(call.results.0);
                            let band = Band {
                                from: row,
                                to: row,
                                ..band
                            };

                            cover.port(&mut self.selection, &[band])?
                        }
                    };

                    Ports::Args { args, ret }
                }
                Protocol::Pair => {
                    let band = Band {
                        to: row + 1,
                        ..band
                    };

                    Ports::Pair(cover.port(&mut self.selection, &[band])?)
                }
            };

            self.selection.requests.push(ports);
        }

        let (mut live, mut copy) = (Vec::new(), Vec::new());
        let (mut planned, mut lived) = (Vec::new(), Vec::new());

        let mut bound: Vec<_> = self
            .selection
            .binds
            .iter()
            .copied()
            .filter(|bind| table_at == 0 && bind.table == 0)
            .collect();

        bound.sort_by_key(|bind| bind.node);

        for at in range(table.nodes) {
            let node = &staged.nodes()[at];
            let index = at as u32;

            let own = Band {
                scope: schedule.scope(index),
                rows: Rows::Every,
                from: schedule.row(index),
                to: schedule.row(index),
            };

            let check = match self.entries[at].is_some_and(Entry::checks) {
                true => {
                    let band = Band {
                        rows: staged.guard(index),
                        ..own
                    };

                    cover.gate(&mut self.selection, &[band])?
                }
                false => Gate::Always,
            };

            let free = matches!(
                node.op,
                Op::Input(_) | Op::State | Op::Stream | Op::Hint | Op::Returned(_)
            );

            let pinned = self.commits[at]
                && (free || self.crosses[at])
                && !(through.is_some() && own.scope == through);

            let define = match pinned && !free {
                true => cover.gate(&mut self.selection, &[own])?,
                false => Gate::Always,
            };

            let bases = self.bases[at];

            peak = peak
                .max(bases.constraints)
                .max(gated(bases.checks, check))
                .max(gated(bases.defines, define));

            let (lives, copy_gate) = match pinned {
                true => {
                    let arises = match node.op {
                        Op::Returned(call) => staged.calls()[call as usize].selector,
                        Op::Hint | Op::Stream => staged.guard(index),
                        _ => Rows::Every,
                    };

                    let band = Band {
                        rows: arises,
                        ..own
                    };

                    self.carried(index, band, &mut live, &mut copy);

                    let from = bound.partition_point(|bind| bind.node < index);

                    for bind in bound[from..].iter().take_while(|bind| bind.node == index) {
                        let unmarked = (0..bind.count)
                            .filter(|&emit| !staged.marks(arises, bind.first + emit * bind.step));

                        live.extend(unmarked.map(|emit| top(bind.row + emit * bind.rows)));
                    }

                    if let Op::Returned(call) = node.op
                        && staged.tables()[staged.calls()[call as usize].table as usize].protocol
                            == Protocol::Pair
                    {
                        let row = schedule.call_row(call);
                        live.push(Band {
                            from: row,
                            to: row,
                            ..band
                        });
                    }

                    let copy_gate = cover.gate(&mut self.selection, &copy)?;
                    let from = lived.len() as u32;

                    lived.extend_from_slice(&live);

                    (Some((from, live.len() as u32)), copy_gate)
                }
                false => (None, Gate::Never),
            };

            planned.push((check, define, copy_gate, lives));

            if node.op == Op::Stream
                && self.commits[at]
                && let Some(looped) = own.scope
            {
                let run = &staged.loops()[looped as usize];
                let (start, block) = (schedule.start(looped), schedule.block(looped));
                let (elements, guard) = (&args[range(node.args)], staged.guard(index));

                for (k, &arg) in elements.iter().enumerate().take(run.trip as usize + 1) {
                    let tied = match arg {
                        Arg::Term(term) => !self.streamed_only(staged, term.index()),
                        Arg::Const(_) => true,
                    };

                    if !tied || !staged.marks(guard, k as u32) {
                        continue;
                    }

                    let row = start + k as u32 * block + own.from;

                    let band = Band {
                        scope: run.parent,
                        rows: run.rows,
                        from: row,
                        to: row,
                    };

                    let gate = cover.gate(&mut self.selection, &[band])?;

                    self.selection.ties.push((index, k as u32, gate));

                    peak = peak.max(gated(self.degree(arg).max(1), gate));
                }
            }
        }

        let answered = match (table_at, table.protocol) {
            (0, _) => Ports::Args {
                args: None,
                ret: None,
            },
            (_, Protocol::Args) => {
                let (inputs, results) = answers(schedule, table);

                let mut port = |row: Option<u32>| match row {
                    Some(row) => cover.port(&mut self.selection, &[top(row)]),
                    None => Ok(None),
                };

                Ports::Args {
                    args: port(inputs)?,
                    ret: port(results)?,
                }
            }
            (_, Protocol::Pair) => {
                let looped =
                    staged.args()[range(table.results)]
                        .first()
                        .and_then(|&arg| match arg {
                            Arg::Term(term) => schedule.scope(term.index() as u32),
                            Arg::Const(_) => None,
                        });

                let port = match looped {
                    Some(looped) => {
                        let opening = schedule.start(looped);
                        let exit = opening + schedule.run_rows(looped) - 1;

                        cover.port(&mut self.selection, &[top(opening), top(exit)])?
                    }
                    None => None,
                };

                Ports::Pair(port)
            }
        };

        self.selection.answers.push(answered);

        let block = height.block;

        let mut bands = Vec::new();
        for (at, selector) in selected.iter_mut().enumerate() {
            let bind = self.selection.binds[at];

            if bind.table as usize != table_at {
                continue;
            }

            *selector = match table_at {
                0 => {
                    bands.clear();
                    bands.extend((0..bind.count).map(|emit| top(bind.row + emit * bind.rows)));

                    cover.port(&mut self.selection, &bands)?
                }
                _ => {
                    let run = Blocks {
                        first: bind.row / block,
                        step: (bind.rows / block).max(1),
                        count: bind.count,
                    };

                    cover.lane(&mut self.selection, top(bind.row % block), run)?
                }
            };
        }

        let cubic = peak >= BUDGET;

        for (check, define, copy, lives) in planned {
            let live = match lives {
                Some(bands) => {
                    cover.lives(&mut self.selection, &lived[range(bands)], first, cubic)?
                }
                None => Lives::Gate(Gate::Always),
            };

            self.selection.nodes.push(Gates {
                check,
                define,
                copy,
                live,
            });
        }

        let rows = height.blocks * block;
        let kept = cover.reach(&self.selection, first, &published);
        let admits = kept.map_or(1, |row| (row + 1).next_power_of_two());

        // The assembly fills a native's table with
        // its chiplet's columns and reads no selector.
        if table.native.is_none() && admits < rows {
            let every = Band {
                scope: None,
                rows: Rows::Every,
                from: 0,
                to: block - 1,
            };

            cover.port(&mut self.selection, &[every])?;
        }

        let count = self.selection.selectors.len() as u32 - first;
        self.selection.tables.push((first, count));

        Ok(())
    }

    /// Collects the bands where node `node` lives, from its own row
    /// `own` to its last reader in its scope and after its loop ends,
    /// and those copying it onto the next, its last reader's row left out.
    fn carried(&self, node: u32, own: Band, live: &mut Vec<Band>, copy: &mut Vec<Band>) {
        let reach = self.reach[node as usize];

        live.clear();
        copy.clear();

        live.push(Band { to: reach, ..own });

        if reach > own.from {
            copy.push(Band {
                to: reach - 1,
                ..own
            });
        }

        let from = self.beyond.partition_point(|&(at, ..)| at < node);

        let mut entries = self.beyond[from..]
            .iter()
            .take_while(|&&(at, ..)| at == node)
            .peekable();

        while let Some(&(_, scope, end, mut to)) = entries.next() {
            while let Some(&&(_, other, _, last)) = entries.peek()
                && other == scope
            {
                to = to.max(last);

                entries.next();
            }

            live.push(Band {
                scope,
                rows: Rows::Every,
                from: end + 1,
                to,
            });

            if to > end {
                copy.push(Band {
                    scope,
                    rows: Rows::Every,
                    from: end,
                    to: to - 1,
                });
            }
        }
    }

    /// Whether input `at` is read through one stream row alone,
    /// that row then holding it with no column of its own.
    fn streamed_only(&self, staged: &Staged, at: usize) -> bool {
        let input = matches!(staged.nodes()[at].op, Op::Input(_));

        input && self.streams[at] == 1 && self.needs[at] == Need::default()
    }

    /// Override of stream `at` whose elements on the passes its guard
    /// marks all are leaves of one pinned binding, refusing pin whose
    /// leaf it holds among other values with no column of its own.
    fn stream_pin<'a>(
        &self,
        staged: &Staged,
        at: usize,
        overrides: &'a [Override],
    ) -> Result<Option<&'a Override>> {
        let node = &staged.nodes()[at];

        if staged.strided(at as u32).is_some() {
            return Ok(overrides.iter().find(|pin| pin.binding == node.seed.span));
        }

        let guard = staged.guard(at as u32);

        let mut read = staged.args()[range(node.args)]
            .iter()
            .zip(0..)
            .filter(|&(_, pass)| staged.marks(guard, pass))
            .map(|(&arg, _)| arg);

        let pinned = |arg: Arg| leaf_pin(staged, arg, overrides);

        let lead = read.clone().next().and_then(pinned);

        if lead.is_some() && read.clone().all(|arg| pinned(arg) == lead) {
            return Ok(lead);
        }

        let lone = read.find_map(|arg| match arg {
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

    /// Counts the terms of each face node `at` builds while it folds,
    /// from the counts its operands carry, each committed one a cell.
    fn folded(&self, staged: &Staged, at: usize, scratch: &mut Scratch) -> Result<Folded> {
        let node = &staged.nodes()[at];
        let inputs = &staged.args()[range(node.args)];

        let cell = Folded {
            word: Terms::CELL,
            bit: Terms::CELL,
            bits: 0,
            width: 0,
        };

        if self.commits[at] {
            return Ok(cell);
        }

        match (self.entries[at], node.op) {
            (Some(_), _) if self.asserted[at] => Ok(cell),
            (Some(entry), _) => {
                scratch.bits.clear();
                scratch.operands.clear();
                scratch.cells.clear();

                for (operand, &arg) in inputs.iter().take(entry.operands()).enumerate() {
                    let (word, bit) = self.face(arg);
                    let width = match input(staged, arg) {
                        Some(
                            Input::Term(Scalar::Word(width))
                            | Input::Constant(Scalar::Word(width), _),
                        ) => usize::from(width),
                        Some(
                            Input::Term(Scalar::Field(tower))
                            | Input::Constant(Scalar::Field(tower), _),
                        ) => tower.bits() as usize,
                        _ => usize::from(entry.operand_width(operand)),
                    };

                    scratch.operands.push((word, scratch.bits.len(), width));
                    scratch.bits.extend(iter::repeat_n(bit, width));
                }

                for cell in entry.kernel().cells() {
                    let count = match cell {
                        Cell::Bits(width) => usize::from(width),
                        Cell::Field(_) => 1,
                    };

                    scratch.cells.extend(iter::repeat_n(Terms::CELL, count));
                }

                let faces: Vec<Faces<'_, Terms>> = scratch
                    .operands
                    .iter()
                    .map(|&(word, start, width)| Faces {
                        word: Some(word),
                        bits: &scratch.bits[start..start + width],
                    })
                    .collect();

                let need = Need {
                    word: true,
                    bits: self.needs[at].bits && entry.gives().bits,
                };

                let roots = Roots {
                    label: form(node.op),
                    gate: Gating::Always,
                };

                entry
                    .constrain(
                        &mut TermCount,
                        roots,
                        &faces,
                        &scratch.cells,
                        need,
                        &mut scratch.out,
                    )
                    .map_err(|refusal| {
                        Error::from(entry_fault(form(node.op), refusal)).at(node.span)
                    })?;

                let word = scratch.out.word.unwrap_or(Terms::CELL);
                let bits = &scratch.out.bits;

                Ok(Folded {
                    word,
                    bit: bits.iter().copied().reduce(Terms::max).unwrap_or(word),
                    bits: bits
                        .iter()
                        .fold(0, |sum: u32, bit| sum.saturating_add(bit.count())),
                    width: bits.len() as u32,
                })
            }
            (None, Op::Gather) => {
                let elements = inputs.get(1..).unwrap_or_default();

                let Some((&first, rest)) = elements.split_first() else {
                    return Ok(cell);
                };

                let base = self.face(first);
                let (word, bit) = rest.iter().fold(base, |(word, bit), &arg| {
                    let (element, element_bit) = self.face(arg);

                    (
                        word.plus(Terms::CELL.times(element.plus(base.0))),
                        bit.plus(Terms::CELL.times(element_bit.plus(base.1))),
                    )
                });

                let width = match (self.needs[at].bits, node.ty) {
                    (true, Scalar::Word(width)) => u32::from(width),
                    (true, Scalar::Field(tower)) => tower.bits(),
                    _ => 0,
                };

                Ok(Folded {
                    word,
                    bit,
                    bits: bit.count().saturating_mul(width),
                    width,
                })
            }
            _ => Ok(cell),
        }
    }

    fn face(&self, arg: Arg) -> (Terms, Terms) {
        match arg {
            Arg::Const(_) => (Terms::CONSTANT, Terms::CONSTANT),
            Arg::Term(term) if self.commits[term.index()] => (Terms::CELL, Terms::CELL),
            Arg::Term(term) => self.terms[term.index()],
        }
    }

    /// Counts the terms a cut of node `at` saves its readers, which
    /// copy `folded` while it folds and read its cell once cut.
    /// Zero where the cut saves nothing or the node is no candidate.
    fn saves(&self, at: usize, folded: Folded) -> u64 {
        let readers = u64::from(self.copies[at]);

        if self.commits[at] || self.asserted[at] || self.degrees[at] <= 1 || readers < 2 {
            return 0;
        }

        let word = (u64::from(folded.word.count()), 1);
        let bits = (u64::from(folded.bits), u64::from(folded.width));

        let (copied, read) = match (self.needs[at].word, self.needs[at].bits) {
            (true, true) => word.max(bits),
            (false, true) => bits,
            _ => word,
        };

        let defined = u64::from(folded.word.count()) + 1;

        (readers * copied).saturating_sub(defined + readers * read)
    }
}

/// Degrees of one node's entry constraints, check and
/// define before their gates, zero where it has none.
#[derive(Clone, Copy, Default)]
struct Bases {
    constraints: u32,
    checks: u32,
    defines: u32,
}

/// Distributed forms of the faces one node builds while it folds, its
/// word, its widest bit, the terms of all its bits and how many it has.
#[derive(Clone, Copy)]
struct Folded {
    word: Terms,
    bit: Terms,
    bits: u32,
    width: u32,
}

/// Buffers `folded` reuses from node to node.
#[derive(Default)]
struct Scratch {
    bits: Vec<Terms>,
    operands: Vec<(Terms, usize, usize)>,
    cells: Vec<Terms>,
    out: Out<Terms>,
}

struct Cover<'a> {
    grid: Grid,
    staged: &'a Staged,
    hasher: RandomState,
    lists: HashMap<Vec<Band>, (u64, Option<u32>)>,
    keys: HashMap<u64, Vec<u32>>,
    kept: Vec<Band>,
    spans: Vec<(u32, u32)>,
    merged: Vec<(u32, u32)>,
}

impl<'a> Cover<'a> {
    fn new(schedule: &'a Schedule, table: usize) -> Self {
        Self {
            grid: Grid::new(schedule, table),
            staged: schedule.staged(),
            hasher: RandomState::new(),
            lists: HashMap::new(),
            keys: HashMap::new(),
            kept: Vec::new(),
            spans: Vec::new(),
            merged: Vec::new(),
        }
    }

    /// Decides the gate of the rows `bands` mark, each row counted
    /// once, leaving no bit where they mark every row or none.
    fn gate(&mut self, selection: &mut Selection, bands: &[Band]) -> Result<Gate> {
        let gate = match self.cover(selection, bands, false)? {
            (0, _) => Gate::Never,
            (_, None) => Gate::Always,
            (_, Some(selector)) => Gate::Bit(selector),
        };

        Ok(gate)
    }

    /// Decides the rows pinned values live on, as the union of two
    /// selectors of the table from `first` on where one fits, sparing
    /// the bit their own selector would take, and as one gate elsewhere.
    fn lives(
        &mut self,
        selection: &mut Selection,
        bands: &[Band],
        first: u32,
        cubic: bool,
    ) -> Result<Lives> {
        keep(bands, &mut self.kept);

        let rows = self.mark()?;
        let height = u64::from(self.grid.height.height);

        let lives = match (rows, self.known(selection, None)) {
            (0, _) => Lives::Gate(Gate::Never),
            (rows, _) if rows >= height => Lives::Gate(Gate::Always),
            (_, Some(selector)) => Lives::Gate(Gate::Bit(selector)),
            (_, None) => match self.either(selection, first, cubic) {
                Some(either) => either,
                None => Lives::Gate(self.gate(selection, bands)?),
            },
        };

        Ok(lives)
    }

    /// Finds two selectors of the table from `first` on whose rows join
    /// into the runs `mark` left, disjoint ones before overlapping ones,
    /// which only `cubic` takes, their pin reaching degree 3.
    fn either(&mut self, selection: &Selection, first: u32, cubic: bool) -> Option<Lives> {
        let count = selection.selectors.len() as u32;
        let spans = |at: u32| &selection.spans[range(selection.covers[at as usize])];

        let inside: Vec<u32> = (first..count)
            .filter(|&at| selection.blocks[at as usize].is_none())
            .filter(|&at| within(spans(at), &self.spans))
            .collect();

        let mut overlapping = None;
        for (at, &a) in inside.iter().enumerate() {
            for &b in &inside[at + 1..] {
                let disjoint = union(spans(a), spans(b), &mut self.merged);

                if self.merged != self.spans {
                    continue;
                }

                let either = Lives::Either {
                    first: a,
                    second: b,
                    disjoint,
                };

                match disjoint {
                    true => return Some(either),
                    false => overlapping = overlapping.or(Some(either)),
                }
            }
        }

        overlapping.filter(|_| cubic)
    }

    /// Picks the selector the bus counts emits over on the rows
    /// `bands` mark, keeping its bit where they mark every row.
    fn port(&mut self, selection: &mut Selection, bands: &[Band]) -> Result<Option<u32>> {
        let (_, selector) = self.cover(selection, bands, true)?;

        if let Some(selector) = selector {
            selection.ordered[selector as usize] = true;
        }

        Ok(selector)
    }

    fn cover(
        &mut self,
        selection: &mut Selection,
        bands: &[Band],
        counted: bool,
    ) -> Result<(u64, Option<u32>)> {
        keep(bands, &mut self.kept);

        let height = u64::from(self.grid.height.height);
        let held = |rows: u64| rows > 0 && (counted || rows < height);

        if let Some(&(rows, selector)) = self.lists.get(self.kept.as_slice())
            && (selector.is_some() || !held(rows))
        {
            return Ok((rows, selector));
        }

        let rows = self.mark()?;
        let selector = match held(rows) {
            true => Some(self.find(selection, None)),
            false => None,
        };

        self.lists.insert(self.kept.clone(), (rows, selector));

        Ok((rows, selector))
    }

    /// Picks the selector the bus counts emits over on the rows
    /// `band` marks in the blocks of `run` and in no other block.
    fn lane(&mut self, selection: &mut Selection, band: Band, run: Blocks) -> Result<Option<u32>> {
        let every = Blocks {
            first: 0,
            step: 1,
            count: self.grid.height.blocks,
        };

        if run == every {
            return self.port(selection, &[band]);
        }

        keep(&[band], &mut self.kept);

        let selector = match self.mark()? {
            0 => None,
            _ => Some(self.find(selection, Some(run))),
        };

        if let Some(selector) = selector {
            selection.ordered[selector as usize] = true;
        }

        Ok(selector)
    }

    /// Finds the selector holding 1 on the runs `mark` left in `blocks`, or in
    /// every block where it names none, or makes one, printed as the kept bands.
    fn find(&mut self, selection: &mut Selection, blocks: Option<Blocks>) -> u32 {
        if let Some(selector) = self.known(selection, blocks) {
            return selector;
        }

        let bucket = self
            .keys
            .entry(self.hasher.hash_one(self.spans.as_slice()))
            .or_default();

        let selector = selection.selectors.len() as u32;

        selection
            .selectors
            .push((selection.bands.len() as u32, self.kept.len() as u32));
        selection.bands.extend_from_slice(&self.kept);
        selection
            .covers
            .push((selection.spans.len() as u32, self.spans.len() as u32));
        selection.spans.extend_from_slice(&self.spans);
        selection.ordered.push(false);
        selection.blocks.push(blocks);

        bucket.push(selector);

        selector
    }

    /// Finds the selector holding 1 on the runs `mark` left in
    /// `blocks` alone, or in every block where it names none.
    fn known(&self, selection: &Selection, blocks: Option<Blocks>) -> Option<u32> {
        let bucket = self
            .keys
            .get(&self.hasher.hash_one(self.spans.as_slice()))?;

        bucket.iter().copied().find(|&selector| {
            selection.blocks[selector as usize] == blocks
                && selection.spans[range(selection.covers[selector as usize])] == self.spans[..]
        })
    }

    /// Finds the highest row hekate must keep in the table, which a selector
    /// from `first` on marks or `published` binds. A result below that row
    /// is safe, where one above it would leave the table free to be cut.
    fn reach(&self, selection: &Selection, first: u32, published: &[Band]) -> Option<u32> {
        let height = self.grid.height;

        let marked = (first as usize..selection.selectors.len()).filter_map(|selector| {
            let last = match selection.blocks[selector] {
                Some(run) => run.first + run.count.saturating_sub(1) * run.step,
                None => height.blocks.saturating_sub(1),
            };

            let &(_, to) = selection.spans[range(selection.covers[selector])].last()?;

            Some(last * height.block + to)
        });

        let mut bound = Vec::new();
        for &band in published {
            self.grid.spans(self.staged, band, &mut bound);
        }

        marked.chain(bound.iter().map(|&(_, to)| to)).max()
    }

    /// Collects the rows the kept bands mark into sorted disjoint runs of
    /// one block, refusing a run past it, and counts them over every block.
    fn mark(&mut self) -> Result<u64> {
        self.spans.clear();

        for &band in &self.kept {
            self.grid.spans(self.staged, band, &mut self.spans);
        }

        self.spans.sort_unstable();
        self.spans.dedup_by(|next, run| {
            let joins = next.0.saturating_sub(1) <= run.1;

            if joins {
                run.1 = run.1.max(next.1);
            }

            joins
        });

        let height = self.grid.height;
        let limit = match height.blocks {
            1 => height.height,
            _ => height.block,
        };

        if self.spans.last().is_some_and(|&(_, to)| to >= limit) {
            return Err(LayoutFault::Rows.into());
        }

        let rows: u64 = self
            .spans
            .iter()
            .map(|&(from, to)| u64::from(to - from) + 1)
            .sum();

        Ok(rows * u64::from(height.blocks))
    }
}

fn input(staged: &Staged, arg: Arg) -> Option<Input> {
    match arg {
        Arg::Term(term) => Some(Input::Term(staged.nodes()[term.index()].ty)),
        Arg::Const(at) => match staged.consts()[at as usize] {
            Constant::Int(value) => value.unsigned().map(Input::Int),
            Constant::Word(word) => Some(Input::Constant(
                Scalar::Word(word.width()),
                [u128::from(word.bits()), 0],
            )),
            Constant::Field(field) => Some(Input::Constant(
                Scalar::Field(field.tower()),
                field.coordinates(),
            )),
        },
    }
}

fn leaf_pin<'a>(staged: &Staged, arg: Arg, overrides: &'a [Override]) -> Option<&'a Override> {
    let Arg::Term(term) = arg else {
        return None;
    };

    let leaf = &staged.nodes()[term.index()];

    match leaf.op {
        Op::Input(_) => overrides.iter().find(|pin| pin.binding == leaf.span),
        _ => None,
    }
}

fn public_leaf(staged: &Staged, at: usize) -> bool {
    let node = &staged.nodes()[at];

    matches!(node.op, Op::Input(_)) && node.seed.kind == SeedKind::Public
}

fn join(need: &mut Need, other: Need) {
    need.word |= other.word;
    need.bits |= other.bits;
}

/// Finds the loop whose transition runs on through the padding of the main
/// table, which it fills from row 0 in one-row blocks on its one path, with
/// no stream, hint, call or inner loop: every row then holds its values.
fn through(schedule: &Schedule, table_at: usize, table: &Table) -> Option<u32> {
    let staged = schedule.staged();
    let height = schedule.height(table_at);

    if table_at != 0 || height.blocks != 1 || height.height <= height.block {
        return None;
    }

    range(table.loops).map(|at| at as u32).find(|&at| {
        let looped = &staged.loops()[at as usize];

        let plain = staged.nodes()[range(looped.nodes)]
            .iter()
            .all(|node| !matches!(node.op, Op::Stream | Op::Hint | Op::Returned(_)));

        let leaf = staged.loops()[range(table.loops)]
            .iter()
            .all(|other| other.parent != Some(at));

        looped.parent.is_none()
            && looped.paths.1 == 1
            && schedule.start(at) == 0
            && schedule.block(at) == 1
            && schedule.run_rows(at) == height.block
            && plain
            && leaf
    })
}

fn keep(bands: &[Band], kept: &mut Vec<Band>) {
    kept.clear();
    kept.extend(bands.iter().copied().filter(|band| band.from <= band.to));
    kept.sort_unstable();
    kept.dedup();
}

fn answers(schedule: &Schedule, table: &Table) -> (Option<u32>, Option<u32>) {
    let staged = schedule.staged();

    let inputs = range(table.nodes)
        .filter(|&at| matches!(staged.nodes()[at].op, Op::Input(_)))
        .filter(|&at| !schedule.by_tape(at as u32))
        .map(|at| schedule.row(at as u32))
        .max();

    let results = staged.args()[range(table.results)]
        .iter()
        .map(|&arg| match arg {
            Arg::Term(term) => schedule.ready(term.index() as u32),
            Arg::Const(_) => 0,
        })
        .max();

    (inputs, results)
}

fn top(row: u32) -> Band {
    Band {
        scope: None,
        rows: Rows::Every,
        from: row,
        to: row,
    }
}

/// Whether every row of sorted runs `inner` lies in sorted runs `outer`.
fn within(inner: &[(u32, u32)], outer: &[(u32, u32)]) -> bool {
    let mut at = 0;

    inner.iter().all(|&(from, to)| {
        while outer.get(at).is_some_and(|&(_, end)| end < from) {
            at += 1;
        }

        outer
            .get(at)
            .is_some_and(|&(start, end)| start <= from && to <= end)
    })
}

/// Joins two sorted runs of rows into `merged`,
/// telling whether no row lies in both.
fn union(first: &[(u32, u32)], second: &[(u32, u32)], merged: &mut Vec<(u32, u32)>) -> bool {
    merged.clear();
    merged.extend_from_slice(first);
    merged.extend_from_slice(second);
    merged.sort_unstable();

    let mut disjoint = true;

    merged.dedup_by(|next, run| {
        let joins = next.0.saturating_sub(1) <= run.1;

        if joins {
            disjoint &= next.0 > run.1;
            run.1 = run.1.max(next.1);
        }

        joins
    });

    disjoint
}

fn gated(degree: u32, gate: Gate) -> u32 {
    match gate {
        Gate::Never => 0,
        Gate::Always => degree,
        Gate::Bit(_) => degree + 1,
    }
}
