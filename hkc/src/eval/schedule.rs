// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::{fmt, slice};

use heka_rt::shape::range;
use hekate_core::config::MAX_FOLD_ARITY_LOG;

use crate::source::Span;

use super::check::Protocol;
use super::fault::{Error, Fault, Result};
use super::native::LINKED;
use super::stage::{Loop, Staged, Table};
use super::term::{Arg, Op, TermId};
use super::{Interpreter, VarId};

/// The most rows heka gives any table, the largest power of two in `u32`.
pub(super) const MAX_ROWS: u32 = 1 << 31;

/// Fewest rows heka gives the main table, one fold round at hekate's
/// largest arity, which the fold requires of the largest polynomial.
const MAIN_ROWS: u32 = 1 << MAX_FOLD_ARITY_LOG;

/// The scope of table top, outside every loop.
const TOP: u32 = u32::MAX;

/// Tells why scheduling stopped, or why a later
/// pass stopped on a fault scheduling also raises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ScheduleFault {
    /// Table that outgrows 2^31 rows.
    TableRows,
}

impl ScheduleFault {
    /// Gives the message of the fault's diagnostic, without its notes.
    pub(crate) fn message(self) -> String {
        match self {
            Self::TableRows => String::from("table outgrows 2^31 rows"),
        }
    }
}

impl From<ScheduleFault> for Fault {
    fn from(fault: ScheduleFault) -> Self {
        Self::Schedule(fault)
    }
}

impl From<ScheduleFault> for Error {
    fn from(fault: ScheduleFault) -> Self {
        Fault::Schedule(fault).into()
    }
}

/// Staged graph with its rows. Each table stacks blocks of equal rows,
/// and each loop, node and call counts its row from its scope's block.
#[derive(Debug)]
pub struct Schedule {
    staged: Staged,
    timeline: Timeline,
    passing: Passing,
}

impl Schedule {
    /// Shows the schedule as Heka data, one record per table
    /// followed by one per loop and one per call of the table.
    pub fn render<'a>(&'a self, interp: &'a Interpreter) -> Text<'a> {
        Text {
            schedule: self,
            interp,
        }
    }

    pub(super) fn staged(&self) -> &Staged {
        &self.staged
    }

    /// Row node `node` lands on, counted from its scope's block.
    pub(super) fn row(&self, node: u32) -> u32 {
        self.timeline.rows[node as usize]
    }

    /// First row of loop `looped` in its scope's block.
    pub(super) fn start(&self, looped: u32) -> u32 {
        self.timeline.loops[looped as usize].start
    }

    /// Rows one iteration of loop `looped` takes.
    pub(super) fn block(&self, looped: u32) -> u32 {
        self.timeline.loops[looped as usize].block
    }

    /// Counts the rows one run of loop `looped` takes, its exit row included.
    pub(super) fn run_rows(&self, looped: u32) -> u32 {
        self.timeline.loops[looped as usize].rows
    }

    /// Gives the blocks of table `table` and the height that pads them.
    pub(super) fn height(&self, table: usize) -> Height {
        self.timeline.tables[table]
    }

    /// Gives the table whose trace `^:mount` merges `table` into,
    /// the one its calls run in, none for table of its own.
    pub(super) fn host(&self, table: usize) -> Option<u32> {
        self.timeline.hosts[table]
    }

    /// Row of call `call` in its scope's block.
    pub(super) fn call_row(&self, call: u32) -> u32 {
        self.timeline.calls[call as usize].row
    }

    /// Gives the first rank of call `call` on each service
    /// of its callee and the count of ranks it takes there.
    pub(super) fn ranks(&self, call: u32) -> (u64, u64) {
        let site = self.timeline.calls[call as usize];

        (site.first, site.count)
    }

    /// Finds the block of its callee that the first emit of
    /// call `call` fills, the callee's blocks taken in rank order.
    pub(super) fn first_block(&self, call: u32) -> u32 {
        let first = self.timeline.calls[call as usize].first;
        let callee = self.staged.calls()[call as usize].table;
        let rows = caller_rows(self.staged.tables()[callee as usize].protocol);

        (first / u64::from(rows)) as u32
    }

    /// Tells whether calls to `table` key their argument `at`,
    /// which they leave out where its input is passed by tape.
    pub(super) fn keyed(&self, table: u32, at: usize) -> bool {
        let inputs = &self.passing.inputs[range(self.passing.ranges[table as usize])];

        inputs
            .get(at)
            .is_none_or(|&input| !self.passing.by_tape[input as usize])
    }

    /// Tells whether input `input` of table function is passed by tape.
    pub(super) fn by_tape(&self, input: u32) -> bool {
        self.passing.by_tape[input as usize]
    }

    /// Finds the call taking tape stream `stream` and the input it is passed at.
    pub(super) fn passed(&self, stream: u32) -> Option<Passed> {
        let streams = &self.passing.streams;
        let at = streams.binary_search_by_key(&stream, |&(at, _)| at).ok()?;

        Some(streams[at].1)
    }

    /// Innermost loop holding node `node`, `None` at table top.
    pub(super) fn scope(&self, node: u32) -> Option<u32> {
        let scope = self.timeline.scopes[node as usize];

        (scope != TOP).then_some(scope)
    }

    /// Row where node `node` is ready to readers in loop `scope`, table
    /// top for `None`, and `None` where the node lives outside `scope`.
    pub(super) fn ready_in(&self, node: u32, scope: Option<u32>) -> Option<u32> {
        self.timeline
            .reach(&self.staged, scope.unwrap_or(TOP), node as usize)
    }

    /// Finds the row where node `node` is ready at table top,
    /// its own row there or the exit row of the top loop holding it.
    pub(super) fn ready(&self, node: u32) -> u32 {
        self.timeline.top(&self.staged, node as usize)
    }
}

/// Row records of one staged graph, one per table, loop, call and node.
#[derive(Debug)]
struct Timeline {
    tables: Vec<Height>,
    hosts: Vec<Option<u32>>,
    loops: Vec<Placement>,
    calls: Vec<Site>,
    rows: Vec<u32>,
    scopes: Vec<u32>,
}

impl Timeline {
    fn place(&mut self, staged: &Staged, table: &Table, scratch: &mut Scratch) -> Result<u32> {
        let (loops, calls) = (staged.loops(), staged.calls());
        let (first, count) = table.loops;
        let top = count as usize;

        let slot = |owner: Option<u32>| owner.map_or(top, |at| (at - first) as usize);

        scratch
            .children
            .group(table.loops, top + 1, |at| slot(loops[at as usize].parent));

        scratch
            .calls
            .group(table.calls, top + 1, |at| slot(calls[at as usize].owner));

        for at in (first..first + count).rev() {
            let looped = &loops[at as usize];
            let index = (at - first) as usize;

            let block = self.body(
                staged,
                at,
                looped.nodes,
                scratch.children.slot(index),
                scratch.calls.slot(index),
            )?;

            let rows = looped
                .trip
                .checked_add(1)
                .and_then(|rows| rows.checked_mul(block));

            self.loops[at as usize] = Placement {
                start: 0,
                block,
                rows: bounded(rows, looped.span)?,
            };
        }

        self.body(
            staged,
            TOP,
            table.nodes,
            scratch.children.slot(top),
            scratch.calls.slot(top),
        )
    }

    fn body(
        &mut self,
        staged: &Staged,
        scope: u32,
        (start, len): (u32, u32),
        children: &[u32],
        calls: &[u32],
    ) -> Result<u32> {
        let (loops, nodes) = (staged.loops(), staged.nodes());
        let end = start + len;

        let mut block = 1;
        let mut node = start;
        let mut children = children.iter().peekable();

        loop {
            if let Some(&&at) = children.peek()
                && loops[at as usize].nodes.0 <= node
            {
                children.next();

                let looped = &loops[at as usize];
                let row = self.start(staged, scope, looped);
                let placed = &mut self.loops[at as usize];

                placed.start = row;
                block = block.max(bounded(row.checked_add(placed.rows), looped.span)?);
                node = looped.nodes.0 + looped.nodes.1;

                continue;
            }

            if node >= end {
                break;
            }

            let data = &nodes[node as usize];

            let row = match data.op {
                Op::Returned(call) => {
                    let call = &staged.calls()[call as usize];
                    let callee = &staged.tables()[call.table as usize];

                    self.latest(staged, scope, call.args) + caller_rows(callee.protocol) - 1
                }
                _ => self.latest(staged, scope, data.args),
            };

            self.scopes[node as usize] = scope;
            self.rows[node as usize] = row;
            block = block.max(bounded(row.checked_add(1), data.span)?);
            node += 1;
        }

        for &at in calls {
            let call = &staged.calls()[at as usize];
            let callee = &staged.tables()[call.table as usize];
            let row = self.latest(staged, scope, call.args);

            self.calls[at as usize].row = row;
            block = block.max(bounded(
                row.checked_add(caller_rows(callee.protocol)),
                call.span,
            )?);
        }

        Ok(block)
    }

    fn start(&self, staged: &Staged, scope: u32, looped: &Loop) -> u32 {
        let inside = range(looped.nodes);

        let states = staged.states()[range(looped.states)]
            .iter()
            .map(|state| state.start);

        let streamed = staged.nodes()[inside.clone()]
            .iter()
            .filter(|node| node.op == Op::Stream)
            .flat_map(|node| staged.args()[range(node.args)].iter().copied())
            .filter(|arg| !matches!(arg, Arg::Term(term) if inside.contains(&term.index())));

        states
            .chain(streamed)
            .map(|arg| self.ready(staged, scope, arg))
            .max()
            .unwrap_or(0)
    }

    fn latest(&self, staged: &Staged, scope: u32, args: (u32, u32)) -> u32 {
        staged.args()[range(args)]
            .iter()
            .map(|&arg| self.ready(staged, scope, arg))
            .max()
            .unwrap_or(0)
    }

    fn ready(&self, staged: &Staged, scope: u32, arg: Arg) -> u32 {
        let Arg::Term(term) = arg else {
            return 0;
        };

        self.reach(staged, scope, term.index()).unwrap_or(0)
    }

    /// Row where node `node` is ready to readers in scope `scope`,
    /// its own row there or the exit row of the loop holding it,
    /// and `None` where the node lives outside `scope`.
    fn reach(&self, staged: &Staged, scope: u32, node: usize) -> Option<u32> {
        let mut at = self.scopes[node];

        if at == scope {
            return Some(self.rows[node]);
        }

        while at != TOP {
            let parent = staged.loops()[at as usize].parent.unwrap_or(TOP);
            if parent == scope {
                let placed = self.loops[at as usize];
                return Some(placed.start + placed.rows - 1);
            }

            at = parent;
        }

        None
    }

    fn top(&self, staged: &Staged, node: usize) -> u32 {
        let mut at = self.scopes[node];

        if at == TOP {
            return self.rows[node];
        }

        while let Some(parent) = staged.loops()[at as usize].parent {
            at = parent;
        }

        let placed = self.loops[at as usize];

        placed.start + placed.rows - 1
    }

    fn count(&mut self, staged: &Staged) -> Result<()> {
        let (tables, calls) = (staged.tables(), staged.calls());

        let mut degree = vec![0u32; tables.len()];
        for call in calls {
            degree[call.table as usize] += 1;
        }

        let mut queue: Vec<u32> = (0..tables.len() as u32)
            .filter(|&at| degree[at as usize] == 0)
            .collect();

        self.tables[0].blocks = 1;

        let mut next = 0;
        while let Some(&at) = queue.get(next) {
            next += 1;

            let height = &mut self.tables[at as usize];
            let blocks = height.blocks;

            let floor = match at {
                0 => MAIN_ROWS,
                _ => 1,
            };

            height.height = match blocks {
                0 => 0,
                _ => (blocks * height.block).next_power_of_two().max(floor),
            };

            for index in range(tables[at as usize].calls) {
                let call = &calls[index];
                let callee = call.table as usize;
                let emits = staged.marked(call.owner, call.selector) * u64::from(blocks);
                let rows = u64::from(caller_rows(tables[callee].protocol));
                let target = &mut self.tables[callee];
                let total = u64::from(target.blocks) + emits;

                if total * u64::from(target.block) > u64::from(MAX_ROWS) {
                    return Err(Error::from(ScheduleFault::TableRows).at(call.span));
                }

                target.blocks = total as u32;
                self.calls[index].count = emits * rows;
                degree[callee] -= 1;

                if degree[callee] == 0 {
                    queue.push(callee as u32);
                }
            }
        }

        match next == tables.len() {
            true => Ok(()),
            false => Err(Fault::Form("schedule", "acyclic table calls").into()),
        }
    }

    /// Hosts each `^:mount` table in the one table its calls
    /// run in, refusing calls from two, and pads every table
    /// of one host's trace to the tallest height among them.
    fn mount(&mut self, staged: &Staged) -> Result<()> {
        let (tables, calls) = (staged.tables(), staged.calls());
        for (host, table) in tables.iter().enumerate() {
            for call in &calls[range(table.calls)] {
                let callee = call.table as usize;

                if !tables[callee].mounted {
                    continue;
                }

                match self.hosts[callee] {
                    Some(other) if other != host as u32 => {
                        let fault = Fault::Form(":mount", "calls from one table");
                        return Err(Error::from(fault).at(call.span));
                    }
                    _ => self.hosts[callee] = Some(host as u32),
                }
            }
        }

        let root = |mut at: usize| {
            while let Some(host) = self.hosts[at] {
                at = host as usize;
            }

            at
        };

        let mut tallest: Vec<u32> = self.tables.iter().map(|height| height.height).collect();
        for (at, height) in self.tables.iter().enumerate() {
            let host = root(at);
            tallest[host] = tallest[host].max(height.height);
        }

        for at in 0..tables.len() {
            self.tables[at].height = tallest[root(at)];
        }

        Ok(())
    }

    fn rank(&mut self, staged: &Staged) {
        let tables = staged.tables().len();

        let mut next = vec![0u64; tables];
        let mut pending: Vec<usize> = (0..tables)
            .rev()
            .filter(|&at| self.hosts[at].is_none())
            .collect();

        while let Some(table) = pending.pop() {
            for at in range(staged.tables()[table].calls) {
                let callee = staged.calls()[at].table as usize;
                let site = &mut self.calls[at];

                site.first = next[callee];
                next[callee] += site.count;
            }

            let hosted = (0..tables)
                .rev()
                .filter(|&at| self.hosts[at] == Some(table as u32));
            pending.extend(hosted);
        }
    }
}

/// Blocks of one table, `block` rows each, padded to `height` rows.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Height {
    pub(super) block: u32,
    pub(super) blocks: u32,
    pub(super) height: u32,
}

/// Rows of one loop, from `start` rows into its scope's block,
/// `block` per iteration and exit row, and `rows` in all.
#[derive(Clone, Copy, Debug, Default)]
struct Placement {
    start: u32,
    block: u32,
    rows: u32,
}

/// Row of call in its scope's block, and its `count`
/// ranks from `first` on each service of its callee.
#[derive(Clone, Copy, Debug, Default)]
struct Site {
    row: u32,
    first: u64,
    count: u64,
}

/// Call that takes tape stream of the main table as its argument, and
/// the input of the call's table whose cell holds the stream's value.
#[derive(Clone, Copy, Debug)]
pub(super) struct Passed {
    pub(super) call: u32,
    pub(super) input: u32,
}

/// Inputs of table functions passed by tape. Stream passed at one takes
/// no column in the main table, and the input's cell holds its value.
#[derive(Debug)]
struct Passing {
    /// Inputs of every table in slot order, each table's by `ranges`.
    inputs: Vec<u32>,
    ranges: Vec<(u32, u32)>,
    by_tape: Vec<bool>,

    /// Streams passed, rising, each with its call and its input.
    streams: Vec<(u32, Passed)>,
}

/// Buffers the pass reuses over tables, the loops
/// and calls of each scope, grouped by scope.
struct Scratch {
    children: Grouped,
    calls: Grouped,
}

/// Items grouped by slot, slot `s` holding `order[starts[s]..starts[s + 1]]`.
#[derive(Default)]
struct Grouped {
    starts: Vec<u32>,
    order: Vec<u32>,
}

impl Grouped {
    fn group(&mut self, (start, len): (u32, u32), slots: usize, slot: impl Fn(u32) -> usize) {
        let items = start..start + len;

        self.starts.clear();
        self.starts.resize(slots + 1, 0);

        for item in items.clone() {
            self.starts[slot(item) + 1] += 1;
        }

        for at in 1..self.starts.len() {
            self.starts[at] += self.starts[at - 1];
        }

        self.order.clear();
        self.order.resize(items.len(), 0);

        for item in items {
            let at = &mut self.starts[slot(item)];

            self.order[*at as usize] = item;
            *at += 1;
        }

        self.starts.copy_within(..slots, 1);
        self.starts[0] = 0;
    }

    fn slot(&self, at: usize) -> &[u32] {
        &self.order[self.starts[at] as usize..self.starts[at + 1] as usize]
    }
}

/// Schedule shown as Heka data.
pub struct Text<'a> {
    schedule: &'a Schedule,
    interp: &'a Interpreter,
}

impl Text<'_> {
    fn name(&self, f: &mut fmt::Formatter<'_>, var: VarId) -> fmt::Result {
        let var = self.interp.var(var);
        let names = &self.interp.forest;

        write!(f, "{}/{}", names.name(var.ns), names.name(var.name))
    }
}

impl fmt::Display for Text<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Schedule {
            staged, timeline, ..
        } = self.schedule;
        let (tables, calls) = (staged.tables(), staged.calls());

        for (at, table) in tables.iter().enumerate() {
            let height = timeline.tables[at];

            f.write_str("[:table ")?;
            self.name(f, table.var)?;
            writeln!(f, " {} {} {}]", height.block, height.blocks, height.height)?;

            for placed in &timeline.loops[range(table.loops)] {
                writeln!(
                    f,
                    "[:loop {} {} {}]",
                    placed.start, placed.block, placed.rows
                )?;
            }

            for index in range(table.calls) {
                let (call, site) = (&calls[index], timeline.calls[index]);

                f.write_str("[:call ")?;
                self.name(f, tables[call.table as usize].var)?;

                match call.owner {
                    Some(owner) => write!(f, " {owner}")?,
                    None => f.write_str(" nil")?,
                }

                writeln!(f, " {} {} {}]", site.row, site.first, site.count)?;
            }
        }

        Ok(())
    }
}

/// Places each table's loops and nodes in one block, counts the
/// blocks over the call graph, pads heights and ranks every call.
pub(crate) fn schedule(staged: Staged) -> Result<Schedule> {
    let mut timeline = Timeline {
        tables: vec![Height::default(); staged.tables().len()],
        hosts: vec![None; staged.tables().len()],
        loops: vec![Placement::default(); staged.loops().len()],
        calls: vec![Site::default(); staged.calls().len()],
        rows: vec![0; staged.nodes().len()],
        scopes: vec![TOP; staged.nodes().len()],
    };

    let mut scratch = Scratch {
        children: Grouped::default(),
        calls: Grouped::default(),
    };

    for (at, table) in staged.tables().iter().enumerate() {
        if let Some(native) = table.native {
            timeline.tables[at].block = LINKED[native as usize].block as u32;
            continue;
        }

        if table.protocol == Protocol::Pair && !paired(&staged, table) {
            let fault = Fault::Form(
                ":pair",
                "table whose top loop runs once or more, starts its states at the arguments \
                 and returns them",
            );

            let first = staged.nodes()[range(table.nodes)].first();

            return Err(match first {
                Some(node) => Error::from(fault).at(node.span),
                None => fault.into(),
            });
        }

        timeline.tables[at].block = timeline.place(&staged, table, &mut scratch)?;
    }

    timeline.count(&staged)?;
    timeline.mount(&staged)?;
    timeline.rank(&staged);

    let passing = passing(&staged, &timeline.scopes);

    Ok(Schedule {
        staged,
        timeline,
        passing,
    })
}

/// Finds the inputs passed by tape, by the rule that heka-check reads off
/// the graph. Every call of such an input's table runs in a loop at the main
/// table's top and passes it a tape stream of that loop nothing else reads.
fn passing(staged: &Staged, scopes: &[u32]) -> Passing {
    let (tables, calls, args) = (staged.tables(), staged.calls(), staged.args());
    let main = tables[0];

    let mut slots = Vec::new();
    let mut ranges = Vec::with_capacity(tables.len());

    for table in tables {
        let first = slots.len();

        slots.extend(
            range(table.nodes).filter_map(|at| match staged.nodes()[at].op {
                Op::Input(slot) => Some((slot, at as u32)),
                _ => None,
            }),
        );
        slots[first..].sort_unstable();

        ranges.push((first as u32, (slots.len() - first) as u32));
    }

    let inputs: Vec<u32> = slots.into_iter().map(|(_, input)| input).collect();

    let mut reads = vec![0u32; staged.nodes().len()];
    let mut read = |operands: &[Arg]| {
        for &arg in operands {
            if let Arg::Term(term) = arg {
                reads[term.index()] += 1;
            }
        }
    };

    for node in &staged.nodes()[range(main.nodes)] {
        read(&args[range(node.args)]);
    }

    for looped in &staged.loops()[range(main.loops)] {
        for state in &staged.states()[range(looped.states)] {
            read(slice::from_ref(&state.start));
        }

        for path in &staged.paths()[range(looped.paths)] {
            read(&args[range(path.next)]);
        }

        read(&args[range(looped.exit)]);
    }

    for effect in &staged.effects()[range(main.effects)] {
        read(&args[range(effect.args)]);
    }

    for call in &calls[range(main.calls)] {
        read(&args[range(call.args)]);
    }

    read(&args[range(main.results)]);

    let mut sites = vec![Vec::new(); tables.len()];
    let mut outside = vec![false; tables.len()];

    for (at, table) in tables.iter().enumerate() {
        for call in range(table.calls) {
            let callee = calls[call].table as usize;

            match at {
                0 => sites[callee].push(call as u32),
                _ => outside[callee] = true,
            }
        }
    }

    let offered = |call: u32, at: usize| {
        let call = &calls[call as usize];
        let looped = call.owner?;
        let Arg::Term(term) = *args[range(call.args)].get(at)? else {
            return None;
        };

        let stream = term.index() as u32;
        let alone = staged.loops()[looped as usize].parent.is_none()
            && scopes[term.index()] == looped
            && staged.strided(stream).is_some()
            && reads[term.index()] == 1;

        alone.then_some(stream)
    };

    let mut by_tape = vec![false; staged.nodes().len()];
    let mut streams = Vec::new();

    for (at, table) in tables.iter().enumerate() {
        let called = !sites[at].is_empty() && !outside[at];

        if !called || table.protocol != Protocol::Args || table.native.is_some() {
            continue;
        }

        for (slot, &input) in inputs[range(ranges[at])].iter().enumerate() {
            let first = streams.len();

            streams.extend(sites[at].iter().map_while(|&call| {
                let passed = Passed { call, input };

                offered(call, slot).map(|stream| (stream, passed))
            }));

            match streams.len() - first == sites[at].len() {
                true => by_tape[input as usize] = true,
                false => streams.truncate(first),
            }
        }
    }

    streams.sort_unstable_by_key(|&(stream, _)| stream);

    Passing {
        inputs,
        ranges,
        by_tape,
        streams,
    }
}

fn paired(staged: &Staged, table: &Table) -> bool {
    let results = &staged.args()[range(table.results)];
    let inputs = range(table.nodes).filter(|&at| matches!(staged.nodes()[at].op, Op::Input(_)));

    staged.loops()[range(table.loops)].iter().any(|looped| {
        let states = &staged.states()[range(looped.states)];

        let started =
            states
                .iter()
                .zip(results)
                .zip(inputs.clone())
                .all(|((state, &result), input)| {
                    result == Arg::Term(TermId::new(state.node))
                        && state.start == Arg::Term(TermId::new(input as u32))
                });

        looped.parent.is_none()
            && looped.trip > 0
            && !states.is_empty()
            && states.len() == results.len()
            && states.len() == inputs.clone().count()
            && started
    })
}

fn caller_rows(protocol: Protocol) -> u32 {
    match protocol {
        Protocol::Args => 1,
        Protocol::Pair => 2,
    }
}

fn bounded(rows: Option<u32>, span: Span) -> Result<u32> {
    rows.filter(|&rows| rows <= MAX_ROWS)
        .ok_or_else(|| Error::from(ScheduleFault::TableRows).at(span))
}
