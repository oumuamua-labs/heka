// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::collections::HashMap;
use std::mem;
use std::ops::Range;

use heka_rt::field::Limbs;
use heka_rt::shape::{Settled, range};

use crate::eval::check::fault::CheckFault;
use crate::eval::check::{Checked, Protocol};
use crate::eval::fault::{Error, Fault, Result};
use crate::eval::term::{Arg, Op, Phase, Scalar, TermId};
use crate::eval::value::{Field, Repr, Static, Value, Word};

use super::shape::{self, Encoder};
use super::slice::{Context, Items, Request, Slice, Source, Wants};
use super::{
    Call, Column, Constant, Effect, Loop, NONE, Node, Path, Plan, Rows, Staged, State, Strided,
    Table,
};

/// What each request of the slice settled into once its loop ended.
#[derive(Clone, Copy)]
enum Resolved {
    /// Fixed column.
    Column(u32),

    /// Constant.
    Constant(u32),

    /// Nothing, the index of each stream that reads one element per row.
    Row,
}

/// Staged graph in progress. It maps each kept term of the check to
/// its node, and each carried value to its state node in its loop.
struct Builder<'a> {
    checked: &'a Checked,
    plan: &'a Plan,
    kept: &'a [bool],
    strided: &'a [(u32, Strided)],
    wants: &'a Wants,
    slice: &'a Slice<'a>,
    requests: &'a [Request],
    resolved: &'a [Resolved],
    captures: &'a [(u32, u32)],
    sites: &'a [u32],
    effects: &'a [u32],
    calls: &'a [u32],

    staged: Staged,
    nodes: Vec<u32>,
    consts: Vec<u32>,
    finals: Vec<u32>,
    columns: Vec<u32>,
    carried: Vec<u32>,
    sources: Vec<u32>,
    stack: Vec<(u32, u32)>,
    leaves: Vec<(usize, u32)>,
    positions: Vec<u32>,
}

impl Builder<'_> {
    fn table(&mut self, table: u32, range: (u32, u32)) -> Result<()> {
        let checked = self.checked;
        let first_node = self.staged.nodes.len() as u32;
        let first_loop = self.staged.loops.len() as u32;

        self.nodes_of(table, range)?;

        let last_loop = self.staged.loops.len() as u32;

        for staged in first_loop..last_loop {
            self.fill(staged)?;
        }

        let first_call = self.staged.calls.len() as u32;

        self.calls_of(table)?;

        let first_effect = self.staged.effects.len() as u32;

        self.effects_of(table)?;

        let (var, protocol, mounted, results, native) = match table {
            0 => (checked.circuit, Protocol::Args, false, (0, 0), None),
            _ => {
                let tabled = &checked.tabled[table as usize - 1];
                let leaves = &checked.args[heka_rt::shape::range(tabled.results)];

                let results = match leaves.is_empty() {
                    true => (0, 0),
                    false => self.operands(leaves, NONE)?,
                };

                (
                    tabled.var,
                    tabled.protocol,
                    tabled.mounted,
                    results,
                    tabled.native,
                )
            }
        };

        let staged = &mut self.staged;

        staged.tables.push(Table {
            var,
            protocol,
            mounted,
            nodes: (first_node, staged.nodes.len() as u32 - first_node),
            loops: (first_loop, last_loop - first_loop),
            calls: (first_call, staged.calls.len() as u32 - first_call),
            effects: (first_effect, staged.effects.len() as u32 - first_effect),
            results,
            native,
        });

        Ok(())
    }

    fn nodes_of(&mut self, table: u32, (start, end): (u32, u32)) -> Result<()> {
        let (checked, plan) = (self.checked, self.plan);
        let loops = &checked.loops;

        let mut next = plan
            .order
            .partition_point(|&at| loops[at as usize].range.0 < start);

        let mut effect = self
            .effects
            .partition_point(|&at| checked.effects[at as usize].table < table);

        let mut stack = mem::take(&mut self.stack);
        let mut id = start;

        stack.clear();

        while id < end {
            while let Some(&(at, staged)) = stack.last()
                && loops[at as usize].range.1 <= id
            {
                self.close(staged);

                stack.pop();
            }

            let owner = plan.table_of[id as usize];

            if owner != table {
                id = checked.tabled[owner as usize - 1].range.1;
                next = plan
                    .order
                    .partition_point(|&at| loops[at as usize].range.0 < id);

                continue;
            }

            self.place(table, &mut effect, id);

            while let Some(&at) = plan.order.get(next)
                && loops[at as usize].range.0 == id
            {
                if plan.witness[at as usize] {
                    let parent = stack.last().map(|&(_, staged)| staged);
                    stack.push((at, self.open(at, parent)));
                }

                next += 1;
            }

            if self.kept[id as usize] {
                self.node(TermId::new(id))?;
            }

            id += 1;
        }

        while let Some((_, staged)) = stack.pop() {
            self.close(staged);
        }

        self.place(table, &mut effect, end);

        self.stack = stack;

        Ok(())
    }

    fn place(&mut self, table: u32, next: &mut usize, id: u32) {
        let checked = self.checked;
        while let Some(&index) = self.effects.get(*next)
            && checked.effects[index as usize].table == table
            && checked.effects[index as usize].at <= id
        {
            self.positions[index as usize] = self.staged.nodes.len() as u32;

            *next += 1;
        }
    }

    fn calls_of(&mut self, table: u32) -> Result<()> {
        let checked = self.checked;
        let sites = self.sites;

        let from = sites.partition_point(|&site| checked.sites[site as usize].caller < table);
        let to = sites.partition_point(|&site| checked.sites[site as usize].caller <= table);

        for &index in &sites[from..to] {
            let site = &checked.sites[index as usize];
            let context = self.wants.sites[index as usize];
            let selector = self.selector(context, site.guards)?;
            let args = self.operands(&checked.args[range(site.args)], context.rows)?;

            let results = match site.results.1 {
                0 => (self.staged.nodes.len() as u32, 0),
                count => (self.nodes[site.results.0 as usize], count),
            };

            self.staged.calls.push(Call {
                table: site.table + 1,
                args,
                results,
                owner: (context.rows != NONE).then_some(context.rows),
                selector,
                span: site.span,
            });
        }

        Ok(())
    }

    fn effects_of(&mut self, table: u32) -> Result<()> {
        let checked = self.checked;
        let effects = self.effects;

        let from = effects.partition_point(|&at| checked.effects[at as usize].table < table);
        let to = effects.partition_point(|&at| checked.effects[at as usize].table <= table);

        for &index in &effects[from..to] {
            let effect = &checked.effects[index as usize];
            let context = self.wants.effects[index as usize];
            let selector = self.selector(context, effect.guards)?;
            let args = self.operands(&checked.args[range(effect.args)], context.rows)?;

            self.staged.effects.push(Effect {
                kind: effect.kind,
                args,
                owner: (context.rows != NONE).then_some(context.rows),
                selector,
                at: self.positions[index as usize],
                span: effect.span,
                ty: effect.ty,
            });
        }

        Ok(())
    }

    fn open(&mut self, at: u32, parent: Option<u32>) -> u32 {
        let (checked, slice) = (self.checked, self.slice);
        let first = self.staged.nodes.len() as u32;

        self.sources.push(at);
        self.staged.loops.push(Loop {
            span: checked.loops[at as usize].span,
            nodes: (first, 0),
            parent,
            rows: Rows::Every,
            trip: slice.trips[at as usize].unwrap_or(0),
            runs: slice.runs[at as usize],
            states: (0, 0),
            paths: (0, 0),
            exit: (0, 0),
        });

        for &request in slice.owned(at) {
            let source = self.requests[request as usize].source;

            let (Source::Term(term), Resolved::Column(column)) =
                (source, self.resolved[request as usize])
            else {
                continue;
            };

            if self.columns[column as usize] != NONE {
                continue;
            }

            let data = checked.graph.data(TermId::new(term));

            self.columns[column as usize] = self.staged.nodes.len() as u32;

            self.staged.nodes.push(Node {
                op: Op::Column(column),
                ty: self.staged.columns[column as usize].ty,
                phase: Phase::Fixed,
                span: data.span,
                seed: data.seed,
                args: (self.staged.args.len() as u32, 0),
            });
        }

        for capture in self.carries(at) {
            let data = checked.graph.data(TermId::new(self.captures[capture].1));

            self.carried[capture] = self.staged.nodes.len() as u32;

            self.staged.nodes.push(Node {
                op: Op::State,
                ty: checked.graph.resolve(data.ty),
                phase: Phase::Witness,
                span: data.span,
                seed: data.seed,
                args: (self.staged.args.len() as u32, 0),
            });
        }

        self.staged.loops.len() as u32 - 1
    }

    fn close(&mut self, staged: u32) {
        let end = self.staged.nodes.len() as u32;
        let nodes = &mut self.staged.loops[staged as usize].nodes;

        nodes.1 = end - nodes.0;
    }

    fn fill(&mut self, staged: u32) -> Result<()> {
        let checked = self.checked;
        let at = self.sources[staged as usize];
        let looped = &checked.loops[at as usize];
        let leaves = looped.leaves.len();
        let outer = self.wants.outer[at as usize];
        let carries = self.carries(at);

        let mut kept = mem::take(&mut self.leaves);

        kept.clear();

        for (leaf, state) in looped.states.iter().enumerate() {
            if let Some(state) = state
                && self.kept[state.index()]
            {
                kept.push((leaf, self.nodes[state.index()]));
            }
        }

        let first_state = self.staged.states.len() as u32;

        for &(leaf, node) in &kept {
            let start = self.operand(looped.starts[leaf], outer)?;
            self.staged.states.push(State { node, start });
        }

        for capture in carries.clone() {
            let term = TermId::new(self.captures[capture].1);
            let start = self.operand(Arg::Term(term), outer)?;

            self.staged.states.push(State {
                node: self.carried[capture],
                start,
            });
        }

        let first_path = self.staged.paths.len() as u32;

        for path in 0..looped.ends.len() {
            let selector = self.rows(self.wants.paths[at as usize] + path as u32)?;
            let start = self.staged.args.len() as u32;

            for &(leaf, _) in &kept {
                let next = self.operand(looped.nexts[path * leaves + leaf], at)?;
                self.staged.args.push(next);
            }

            for capture in carries.clone() {
                let node = TermId::new(self.carried[capture]);
                self.staged.args.push(Arg::Term(node));
            }

            self.staged.paths.push(Path {
                selector,
                next: (start, self.staged.args.len() as u32 - start),
            });
        }

        let exit = self.staged.args.len() as u32;

        for &arg in &looped.exit {
            if let Arg::Term(term) = arg
                && term.index() as u32 >= looped.range.0
                && self.kept[term.index()]
            {
                let node = TermId::new(self.nodes[term.index()]);
                self.staged.args.push(Arg::Term(node));
            }
        }

        let rows = match self.wants.ran[at as usize] {
            NONE => Rows::Every,
            request => self.rows(request)?,
        };

        let states = self.staged.states.len() as u32;
        let paths = self.staged.paths.len() as u32;
        let args = self.staged.args.len() as u32;
        let target = &mut self.staged.loops[staged as usize];

        target.rows = rows;
        target.states = (first_state, states - first_state);
        target.paths = (first_path, paths - first_path);
        target.exit = (exit, args - exit);

        self.leaves = kept;

        Ok(())
    }

    fn node(&mut self, id: TermId) -> Result<()> {
        let checked = self.checked;
        let data = *checked.graph.data(id);
        let at = self.plan.loop_of[id.index()];
        let picks = self.wants.picks(checked, self.plan, self.requests, id);
        let args = checked.graph.args(id);

        let (op, args) = match data.op {
            Op::Stream if picks.is_some() => (Op::Stream, &args[1..]),
            Op::Stream => (Op::Gather, args),
            Op::Returned(site) => (Op::Returned(self.calls[site as usize]), args),
            op => (op, args),
        };

        let (first, node) = (
            self.staged.args.len() as u32,
            self.staged.nodes.len() as u32,
        );

        let taped = self
            .strided
            .binary_search_by_key(&(id.index() as u32), |&(term, _)| term);

        let ty = checked.graph.resolve(data.ty);

        match (taped, picks) {
            (Ok(index), _) => self.staged.strided.push((node, self.strided[index].1)),
            (Err(_), Some(picks)) => {
                let guard = self.guard(id.index() as u32)?;

                let mut zero = None;
                for (k, item) in picks.items().enumerate() {
                    let runs = self.staged.marks(guard, k as u32);

                    // heka-check lets at most one element, read or not, name input of no column
                    let named = item
                        .map(|item| args[item as usize])
                        .filter(|&arg| match arg {
                            Arg::Term(term) => {
                                runs || !matches!(checked.graph.data(term).op, Op::Input(_))
                            }
                            Arg::Const(_) => true,
                        });

                    let arg = match named {
                        Some(Arg::Term(term)) if checked.graph.data(term).phase != Phase::Fixed => {
                            self.own(term.index() as u32)?
                        }
                        Some(arg) => self.operand(arg, at)?,
                        None => Arg::Const(*zero.get_or_insert_with(|| {
                            self.staged.consts.push(decode([0, 0], ty));

                            self.staged.consts.len() as u32 - 1
                        })),
                    };

                    self.staged.args.push(arg);
                }
            }
            (Err(_), None) => {
                for &arg in args {
                    let arg = self.operand(arg, at)?;
                    self.staged.args.push(arg);
                }
            }
        }

        self.nodes[id.index()] = node;

        self.staged.nodes.push(Node {
            op,
            ty,
            phase: data.phase,
            span: data.span,
            seed: data.seed,
            args: (first, self.staged.args.len() as u32 - first),
        });

        Ok(())
    }

    /// Returns `arg` as readers on the rows of loop `at` see it. The
    /// answer depends on `at`, since columns and carried states belong to loops.
    fn operand(&mut self, arg: Arg, at: u32) -> Result<Arg> {
        let term = match arg {
            Arg::Const(index) => return self.literal(index),
            Arg::Term(term) => term,
        };

        let index = term.index() as u32;
        let data = *self.checked.graph.data(term);

        if data.phase != Phase::Fixed {
            return self.witness(index, at);
        }

        let wanted = self
            .wants
            .map
            .get(&(index, at))
            .map(|&request| self.resolved[request as usize]);

        match wanted {
            Some(Resolved::Column(column)) => {
                Ok(Arg::Term(TermId::new(self.columns[column as usize])))
            }
            Some(Resolved::Constant(constant)) => Ok(Arg::Const(constant)),
            Some(Resolved::Row) => Err(Error::from(Fault::Form(
                "stage",
                "column for every stream index read as value",
            ))
            .at(data.span)),
            None => self.last(index, at),
        }
    }

    fn operands(&mut self, args: &[Arg], at: u32) -> Result<(u32, u32)> {
        let start = self.staged.args.len() as u32;
        for &arg in args {
            let arg = self.operand(arg, at)?;
            self.staged.args.push(arg);
        }

        Ok((start, self.staged.args.len() as u32 - start))
    }

    fn witness(&self, term: u32, mut at: u32) -> Result<Arg> {
        while at != NONE && term < self.checked.loops[at as usize].range.0 {
            if let Ok(capture) = self.captures.binary_search(&(at, term)) {
                return Ok(Arg::Term(TermId::new(self.carried[capture])));
            }

            at = self.plan.parents[at as usize].unwrap_or(NONE);
        }

        self.own(term)
    }

    fn own(&self, term: u32) -> Result<Arg> {
        match self.nodes[term as usize] {
            NONE => {
                let span = self.checked.graph.data(TermId::new(term)).span;

                Err(Error::from(Fault::Form("stage", "node for every witness operand")).at(span))
            }
            node => Ok(Arg::Term(TermId::new(node))),
        }
    }

    fn last(&mut self, term: u32, at: u32) -> Result<Arg> {
        let plan = self.plan;
        let data = *self.checked.graph.data(TermId::new(term));

        if plan.common(plan.loop_of[term as usize], at) != NONE {
            return Err(Error::from(Fault::Form(
                "stage",
                "column for every fixed value read on rows",
            ))
            .at(data.span));
        }

        if self.finals[term as usize] == NONE {
            let value = self.slice.value(term);

            let constant = match value.0 {
                Repr::Nil => decode([0, 0], self.checked.graph.resolve(data.ty)),
                _ => untyped(value).map_err(|error| error.at(data.span))?,
            };

            self.finals[term as usize] = self.constant(constant);
        }

        Ok(Arg::Const(self.finals[term as usize]))
    }

    fn literal(&mut self, index: u32) -> Result<Arg> {
        if self.consts[index as usize] == NONE {
            let constant = untyped(&self.checked.graph.consts()[index as usize])?;
            self.consts[index as usize] = self.constant(constant);
        }

        Ok(Arg::Const(self.consts[index as usize]))
    }

    fn constant(&mut self, constant: Constant) -> u32 {
        self.staged.consts.push(constant);

        self.staged.consts.len() as u32 - 1
    }

    fn selector(&self, context: Context, guards: (u32, u32)) -> Result<Rows> {
        match context.guard {
            Some(request) => self.rows(request),
            None if self.slice.holds(&self.checked.guards[range(guards)])? => Ok(Rows::Every),
            None => Ok(Rows::Never),
        }
    }

    fn guard(&self, term: u32) -> Result<Rows> {
        let guards = &self.wants.guards;

        let Ok(at) = guards.binary_search_by_key(&term, |guard| guard.term) else {
            return Ok(Rows::Every);
        };

        match guards[at].request {
            NONE => match self.slice.holds(&self.wants.arms[range(guards[at].arms)])? {
                true => Ok(Rows::Every),
                false => Ok(Rows::Never),
            },
            request => self.rows(request),
        }
    }

    fn rows(&self, request: u32) -> Result<Rows> {
        match self.resolved[request as usize] {
            Resolved::Column(column) => Ok(Rows::Marked(column)),
            Resolved::Constant(constant) => match self.staged.consts[constant as usize] {
                Constant::Word(word) if word.bits() == 0 => Ok(Rows::Never),
                _ => Ok(Rows::Every),
            },
            Resolved::Row => Err(Fault::Form("stage", "column for every selector").into()),
        }
    }

    fn carries(&self, at: u32) -> Range<usize> {
        let from = self.captures.partition_point(|&(owner, _)| owner < at);
        let to = self.captures.partition_point(|&(owner, _)| owner <= at);

        from..to
    }
}

/// Settles the columns the slice filled, then copies what
/// the circuit computes into one graph, table by table.
pub(super) fn build(
    checked: &Checked,
    plan: &Plan,
    kept: &[bool],
    strided: &[(u32, Strided)],
    wants: &Wants,
    mut slice: Slice,
) -> Result<Staged> {
    let mut staged = Staged::default();
    let mut requests = mem::take(&mut slice.requests);
    let mut resolved = Vec::with_capacity(requests.len());
    let mut heads = HashMap::new();
    let mut next = Vec::new();

    for (at, request) in requests.iter_mut().enumerate() {
        let settled = match matches!(request.items, Items::Named(_)) && wants.uses[at] == 0 {
            true => Resolved::Row,
            false => {
                if let (Source::Term(term), Scalar::Int(_)) = (request.source, request.ty) {
                    let span = checked.graph.data(TermId::new(term)).span;
                    return Err(Error::from(CheckFault::OpenWidth(None)).at(span));
                }

                let encoder = mem::replace(&mut request.encoder, Encoder::new(request.ty));

                settle(
                    &mut staged,
                    &mut heads,
                    &mut next,
                    encoder,
                    request.ty,
                    request.owner,
                )
            }
        };

        resolved.push(settled);
    }

    let captures = captures(checked, plan, kept, wants, &requests);

    let mut sites: Vec<u32> = (0..checked.sites.len() as u32).collect();
    let mut effects: Vec<u32> = (0..checked.effects.len() as u32).collect();

    sites.sort_by_key(|&site| checked.sites[site as usize].caller);
    effects.sort_by_key(|&effect| checked.effects[effect as usize].table);

    let mut calls = vec![NONE; sites.len()];
    for (call, &site) in sites.iter().enumerate() {
        calls[site as usize] = call as u32;
    }

    let columns = staged.columns.len();

    let mut builder = Builder {
        checked,
        plan,
        kept,
        strided,
        wants,
        slice: &slice,
        requests: &requests,
        resolved: &resolved,
        captures: &captures,
        sites: &sites,
        effects: &effects,
        calls: &calls,
        staged,
        nodes: vec![NONE; checked.graph.len()],
        consts: vec![NONE; checked.graph.consts().len()],
        finals: vec![NONE; checked.graph.len()],
        columns: vec![NONE; columns],
        carried: vec![NONE; captures.len()],
        sources: Vec::new(),
        stack: Vec::new(),
        leaves: Vec::new(),
        positions: vec![0; checked.effects.len()],
    };

    builder.table(0, (0, checked.graph.len() as u32))?;

    for (at, tabled) in checked.tabled.iter().enumerate() {
        builder.table(at as u32 + 1, tabled.range)?;
    }

    for guard in &wants.guards {
        let node = builder.nodes[guard.term as usize];

        if node == NONE {
            continue;
        }

        let rows = builder.guard(guard.term)?;

        if rows != Rows::Every {
            builder.staged.guards.push((node, rows));
        }
    }

    builder
        .staged
        .guards
        .sort_unstable_by_key(|&(node, _)| node);

    let mut reads = vec![Rows::Never; builder.staged.columns.len()];
    for (at, request) in requests.iter().enumerate() {
        let Resolved::Column(column) = resolved[at] else {
            continue;
        };

        let guard = match request.source {
            Source::Term(term) if plan.loop_of[term as usize] == request.owner => wants
                .reads
                .binary_search_by_key(&term, |read| read.term)
                .ok(),
            _ => None,
        };

        let rows = match guard {
            Some(read) => builder.rows(wants.reads[read].request)?,
            None => Rows::Every,
        };

        reads[column as usize] = join(reads[column as usize], rows);
    }

    for (column, rows) in builder.staged.columns.iter_mut().zip(reads) {
        column.reads = rows;
    }

    let mut staged_of = vec![NONE; checked.loops.len()];
    for (staged, &at) in builder.sources.iter().enumerate() {
        staged_of[at as usize] = staged as u32;
    }

    for column in &mut builder.staged.columns {
        column.owner = staged_of[column.owner as usize];
    }

    for call in &mut builder.staged.calls {
        call.owner = call.owner.map(|at| staged_of[at as usize]);
    }

    for effect in &mut builder.staged.effects {
        effect.owner = effect.owner.map(|at| staged_of[at as usize]);
    }

    Ok(builder.staged)
}

fn settle(
    staged: &mut Staged,
    heads: &mut HashMap<u64, u32>,
    next: &mut Vec<u32>,
    encoder: Encoder,
    ty: Scalar,
    owner: u32,
) -> Resolved {
    let marks = (
        staged.store.len(ty.pack()),
        staged.runs.len(),
        staged.rows.len(),
    );

    let shape = match encoder.settle(false, &mut staged.store, &mut staged.runs, &mut staged.rows) {
        Settled::Constant(bits) => {
            staged.consts.push(decode(bits, ty));

            return Resolved::Constant(staged.consts.len() as u32 - 1);
        }
        Settled::Shaped(shape) => shape,
    };

    let key = shape::key(&staged.store, &staged.runs, &staged.rows, ty, owner, shape);

    let mut twin = heads.get(&key).copied().unwrap_or(NONE);
    while twin != NONE {
        let column = staged.columns[twin as usize];

        let equal = (column.ty, column.owner) == (ty, owner)
            && shape::same(
                &staged.store,
                &staged.runs,
                &staged.rows,
                ty,
                column.shape,
                shape,
            );

        if equal {
            staged.store.truncate(ty.pack(), marks.0);
            staged.runs.truncate(marks.1);
            staged.rows.truncate(marks.2);

            return Resolved::Column(twin);
        }

        twin = next[twin as usize];
    }

    let column = staged.columns.len() as u32;

    next.push(heads.insert(key, column).unwrap_or(NONE));
    staged.columns.push(Column {
        ty,
        owner,
        shape,
        reads: Rows::Every,
    });

    Resolved::Column(column)
}

/// Lists each witness value loop rows read from before the loop
/// starts, as pairs of loop and term, sorted for search.
fn captures(
    checked: &Checked,
    plan: &Plan,
    kept: &[bool],
    wants: &Wants,
    requests: &[Request],
) -> Vec<(u32, u32)> {
    let graph = &checked.graph;

    let mut captures = Vec::new();
    for id in graph.ids() {
        if !kept[id.index()] || wants.picks(checked, plan, requests, id).is_some() {
            continue;
        }

        let at = plan.loop_of[id.index()];

        for &arg in graph.args(id) {
            carry(checked, plan, &mut captures, arg, at);
        }
    }

    for &at in &plan.order {
        if !plan.witness[at as usize] {
            continue;
        }

        let looped = &checked.loops[at as usize];
        let leaves = looped.leaves.len();
        let outer = wants.outer[at as usize];

        for (leaf, state) in looped.states.iter().enumerate() {
            let Some(state) = state else {
                continue;
            };

            if !kept[state.index()] {
                continue;
            }

            carry(checked, plan, &mut captures, looped.starts[leaf], outer);

            for path in 0..looped.ends.len() {
                carry(
                    checked,
                    plan,
                    &mut captures,
                    looped.nexts[path * leaves + leaf],
                    at,
                );
            }
        }
    }

    for (site, context) in checked.sites.iter().zip(&wants.sites) {
        for &arg in &checked.args[range(site.args)] {
            carry(checked, plan, &mut captures, arg, context.rows);
        }
    }

    for (effect, context) in checked.effects.iter().zip(&wants.effects) {
        for &arg in &checked.args[range(effect.args)] {
            carry(checked, plan, &mut captures, arg, context.rows);
        }
    }

    captures.sort_unstable();
    captures.dedup();

    captures
}

fn carry(checked: &Checked, plan: &Plan, captures: &mut Vec<(u32, u32)>, arg: Arg, mut at: u32) {
    let Arg::Term(term) = arg else {
        return;
    };

    if checked.graph.data(term).phase != Phase::Witness {
        return;
    }

    let term = term.index() as u32;

    while at != NONE && term < checked.loops[at as usize].range.0 {
        captures.push((at, term));

        at = plan.parents[at as usize].unwrap_or(NONE);
    }
}

fn untyped(value: &Value) -> Result<Constant> {
    match &value.0 {
        Repr::Int(int) if !int.negative() => Ok(Constant::Int(*int)),
        Repr::Word(word) => Ok(Constant::Word(*word)),
        Repr::Field(field) => Ok(Constant::Field(*field)),
        _ => Err(Fault::Form("stage", "number from 0 in every operand").into()),
    }
}

fn decode(bits: Limbs, ty: Scalar) -> Constant {
    match ty {
        Scalar::Field(tower) => Constant::Field(Field::from_flat(tower, bits)),
        Scalar::Word(width) => Constant::Word(Word::new(width, bits[0] as u64)),
        Scalar::Int(_) => Constant::Int(Static::new(false, bits[0])),
    }
}

/// Joins the rows two terms read one column on,
/// every row where they mark it apart.
fn join(reads: Rows, more: Rows) -> Rows {
    match (reads, more) {
        (Rows::Never, rows) | (rows, Rows::Never) => rows,
        (Rows::Marked(first), Rows::Marked(second)) if first == second => reads,
        _ => Rows::Every,
    }
}
