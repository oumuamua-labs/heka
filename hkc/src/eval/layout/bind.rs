// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::collections::{BTreeMap, HashMap};

use heka_rt::shape::range;

use crate::eval::fault::{Error, Result};
use crate::eval::schedule::Schedule;
use crate::eval::stage::{Staged, Strided};
use crate::eval::term::Op;

use super::fault::LayoutFault;
use super::{Bind, Link, Number, Role};

const NONE: u32 = u32::MAX;

/// Base of the channel of a holder whose key names its followers' row
/// by no constant, taken with its node's number added. heka-check reads
/// a channel below this base as one counted for one row of followers.
const APART: u128 = 1 << 64;

/// Stream or input of the main table that reads its tape, held by node `cell`
/// of table `table`, itself or the input it is passed at. `row` gives the row
/// of its cell on each iteration, a multiple of `block` rows past `origin`.
struct Reader<'a> {
    node: u32,
    table: u32,
    cell: u32,
    looped: Option<u32>,
    tape: Strided,
    origin: u32,
    block: u32,

    /// Iterations a passed stream's call runs on and its tape names,
    /// rising, after `skipped` iterations the call runs on before them.
    marked: Option<&'a [u32]>,
    skipped: u32,
}

impl Reader<'_> {
    fn passes(&self) -> impl Iterator<Item = u32> + '_ {
        let count = match self.marked {
            Some(marked) => marked.len() as u32,
            None => self.tape.count,
        };

        (0..count).map(|emit| match self.marked {
            Some(marked) => marked[emit as usize],
            None => self.tape.first + emit,
        })
    }

    fn slot(&self, pass: u32) -> usize {
        let steps = i64::from(pass - self.tape.first);

        (i64::from(self.tape.base) + i64::from(self.tape.stride) * steps) as usize
    }

    fn pass(&self, slot: usize) -> u32 {
        let steps = (slot as i64 - i64::from(self.tape.base)) / i64::from(self.tape.stride);

        self.tape.first + steps as u32
    }

    fn row(&self, pass: u32) -> u32 {
        let emit = match self.marked {
            Some(marked) => self.skipped + marked.partition_point(|&at| at < pass) as u32,
            None => pass,
        };

        self.origin + emit * self.block
    }
}

/// Iterations one bind emits on, `count` of them from `first` in steps
/// of `step`, the first on row `row` and each next `rows` rows on.
#[derive(Clone, Copy)]
struct Run {
    first: u32,
    step: u32,
    count: u32,
    row: u32,
    rows: u32,
    other_row: u32,
    other_rows: i64,
}

impl Run {
    fn new(pass: u32, row: u32, other_row: u32) -> Self {
        Self {
            first: pass,
            step: 1,
            count: 1,
            row,
            rows: 0,
            other_row,
            other_rows: 0,
        }
    }

    fn follows(&self, pass: u32, row: u32, other_row: u32) -> bool {
        let next = (
            self.first + self.step * self.count,
            self.row + self.rows * self.count,
            i64::from(self.other_row) + self.other_rows * i64::from(self.count),
        );

        self.count == 1 || (pass, row, i64::from(other_row)) == next
    }

    fn push(&mut self, pass: u32, row: u32, other_row: u32) {
        if self.count == 1 {
            self.step = pass - self.first;
            self.rows = row - self.row;
            self.other_rows = i64::from(other_row) - i64::from(self.other_row);
        }

        self.count += 1;
    }

    fn passes(self) -> impl Iterator<Item = u32> {
        (0..self.count).map(move |emit| self.first + emit * self.step)
    }

    fn bind(self, reader: &Reader, role: Role, key: [Number; 3]) -> Bind {
        Bind {
            node: reader.node,
            table: reader.table,
            cell: reader.cell,
            role,
            first: self.first,
            step: self.step,
            count: self.count,
            row: self.row,
            rows: self.rows,
            key,
        }
    }
}

/// Emit of one reader on tape slot another reader reads too.
#[derive(Clone, Copy)]
struct Emit {
    pass: u32,
    other: u32,
    other_row: u32,

    /// Channel of the slot's holder, which follower reads and holder leaves zero.
    channel: u128,
}

/// Other reader of tape slot `slot`, by its place among
/// the readers, with the iteration it reads the slot on.
struct Met {
    slot: usize,
    other: usize,
    pass: u32,
}

/// Readers of each tape slot of the main table,
/// at most two, by their place among `readers`.
struct Shared<'a> {
    readers: &'a [Reader<'a>],
    sharers: Vec<[u32; 2]>,
}

impl<'a> Shared<'a> {
    fn new(staged: &Staged, readers: &'a [Reader<'a>]) -> Result<Option<Self>> {
        let slots = readers
            .iter()
            .flat_map(|reader| reader.passes().map(|pass| reader.slot(pass)))
            .max()
            .map_or(0, |last| last + 1);

        let mut sharers = vec![[NONE; 2]; slots];
        let mut shared = false;

        for (at, reader) in readers.iter().enumerate() {
            let at = at as u32;
            let refused = |fault| Error::from(fault).at(staged.nodes()[reader.node as usize].span);

            for pass in reader.passes() {
                let slot = reader.slot(pass);

                sharers[slot] = match sharers[slot] {
                    [NONE, _] => [at, NONE],
                    [first, second] if first == at || second == at => {
                        return Err(refused(LayoutFault::Reread(slot)));
                    }
                    [first, NONE] => {
                        shared = true;

                        [first, at]
                    }
                    _ => return Err(refused(LayoutFault::Crowded(slot))),
                };
            }
        }

        Ok(shared.then_some(Self { readers, sharers }))
    }

    fn met(&self, at: usize, pass: u32) -> Option<Met> {
        let slot = self.readers[at].slot(pass);

        let other = match self.sharers[slot] {
            [_, NONE] => return None,
            [first, second] if first as usize == at => second,
            [first, _] => first,
        } as usize;

        Some(Met {
            slot,
            other,
            pass: self.readers[other].pass(slot),
        })
    }

    /// Input holds against its stream, which lets one bind of that
    /// stream follow every input of one row. Of two streams the one
    /// in the later loop holds, and in one loop the later node.
    fn holds(&self, at: usize, other: usize) -> bool {
        let order = |at: usize| {
            let reader = &self.readers[at];

            (reader.looped.is_none(), reader.looped, reader.node)
        };

        order(at) > order(other)
    }
}

/// Binds planned, those of holders first, and the link columns they read.
struct Planned {
    binds: Vec<Bind>,
    links: Vec<Link>,

    /// Holder's bind of each tape slot two readers read, by its place in `binds`.
    lanes: Vec<u32>,

    /// Channel of each holder's bind, in the order of `binds`.
    channels: Vec<u128>,

    /// Count of holder binds that name each row of followers by constant,
    /// which is the channel of the next one. Holders that differ in that row
    /// share channel zero, and one bind of a follower meets many of them.
    counted: HashMap<u128, u32>,
}

impl Planned {
    /// Closes the binds of `reader` in `role` over `emits`. Emits that meet one
    /// reader on several slots go to `pair`, and the rest go by row and channel
    /// of the other reader, each group into the longest runs in progression.
    fn close(&mut self, reader: &Reader, role: Role, emits: &mut [Emit]) {
        emits.sort_unstable_by_key(|emit| (emit.other, emit.pass));

        let mut alone = Vec::new();

        for met in emits.chunk_by(|one, next| one.other == next.other) {
            match met {
                [emit] => alone.push(*emit),
                _ => self.pair(reader, role, met),
            }
        }

        let keyed = |emit: &Emit| (emit.other_row, emit.channel);

        alone.sort_unstable_by_key(|emit| (keyed(emit), emit.pass));

        for met in alone.chunk_by(|one, next| keyed(one) == keyed(next)) {
            let other = Number::Constant(u128::from(met[0].other_row));

            runs(reader, met, |run| {
                self.push(reader, role, run, other, met[0].channel)
            });
        }
    }

    /// Closes one bind of `reader` for each run in progression of the slots of
    /// `met`, all shared with one other reader. A key reads that reader's row
    /// off its own row where the two sit on one, and off a link column elsewhere.
    fn pair(&mut self, reader: &Reader, role: Role, met: &[Emit]) {
        let rows = met
            .iter()
            .map(|emit| (reader.row(emit.pass), emit.other_row));

        let other = match rows.clone().all(|(own, row)| own == row) {
            true => Number::Row,
            false => Number::Link(self.link(reader.table, rows)),
        };

        runs(reader, met, |run| {
            self.push(reader, role, run, other, met[0].channel)
        });
    }

    fn push(&mut self, reader: &Reader, role: Role, run: Run, other: Number, channel: u128) {
        let channel = Number::Constant(match role {
            Role::Holder => self.hold(reader, run, other),
            Role::Follower => channel,
        });

        let key = match role {
            Role::Holder => [Number::Row, other, channel],
            Role::Follower => [other, Number::Row, channel],
        };

        self.binds.push(run.bind(reader, role, key));
    }

    /// Records the next bind as holder of the slots of `run` and gives its channel.
    /// Holder whose followers' row is one constant takes the next channel counted
    /// for that row, and any other holder takes `APART` plus its node's number.
    fn hold(&mut self, reader: &Reader, run: Run, other: Number) -> u128 {
        let channel = match other {
            Number::Constant(row) => {
                let held = self.counted.entry(row).or_insert(0);

                *held += 1;

                u128::from(*held - 1)
            }
            Number::Row | Number::Link(_) => APART + u128::from(reader.node),
        };

        let lane = self.binds.len() as u32;
        for pass in run.passes() {
            self.lanes[reader.slot(pass)] = lane;
        }

        self.channels.push(channel);

        channel
    }

    /// Gives the link column of table `table` that holds each row of `rows`
    /// on the row it is paired with, the first to hold no other row there.
    fn link(&mut self, table: u32, rows: impl Iterator<Item = (u32, u32)> + Clone) -> u32 {
        let free = |link: &Link| {
            let fits = |(at, row)| link.rows.get(&at).is_none_or(|&held| held == row);

            link.table == table && rows.clone().all(fits)
        };

        let column = match self.links.iter().position(free) {
            Some(column) => column,
            None => {
                self.links.push(Link {
                    table,
                    rows: BTreeMap::new(),
                });

                self.links.len() - 1
            }
        };

        self.links[column].rows.extend(rows);

        column as u32
    }
}

/// Plans the binds of the main table's tape and the link columns they read.
/// On each tape slot two readers share, one holds and the other follows.
pub(super) fn plan(schedule: &Schedule) -> Result<(Vec<Bind>, Vec<Link>)> {
    let marked = marked(schedule);
    let readers = readers(schedule, &marked);

    let Some(shared) = Shared::new(schedule.staged(), &readers)? else {
        return Ok((Vec::new(), Vec::new()));
    };

    let mut planned = Planned {
        binds: Vec::new(),
        links: Vec::new(),
        lanes: vec![NONE; shared.sharers.len()],
        channels: Vec::new(),
        counted: HashMap::new(),
    };

    let mut emits = Vec::new();

    for role in [Role::Holder, Role::Follower] {
        for (at, reader) in readers.iter().enumerate() {
            emits.clear();
            emits.extend(reader.passes().filter_map(|pass| {
                let met = shared.met(at, pass)?;

                let channel = match (role, shared.holds(at, met.other)) {
                    (Role::Holder, true) => 0,
                    (Role::Follower, false) => planned.channels[planned.lanes[met.slot] as usize],
                    _ => return None,
                };

                Some(Emit {
                    pass,
                    other: met.other as u32,
                    other_row: readers[met.other].row(met.pass),
                    channel,
                })
            }));

            planned.close(reader, role, &mut emits);
        }
    }

    Ok((planned.binds, planned.links))
}

/// Lists the iterations each call of the main table runs on,
/// rising, for the calls that take a tape stream passed to them.
fn marked(schedule: &Schedule) -> Vec<Vec<u32>> {
    let staged = schedule.staged();
    let main = staged.tables()[0];

    let mut marked = vec![Vec::new(); main.calls.1 as usize];

    for node in range(main.nodes) {
        let Some(passed) = schedule.passed(node as u32) else {
            continue;
        };

        let call = &staged.calls()[passed.call as usize];
        let runs = &mut marked[(passed.call - main.calls.0) as usize];

        if let (true, Some(owner)) = (runs.is_empty(), call.owner) {
            let trip = staged.loops()[owner as usize].trip;

            runs.extend((0..=trip).filter(|&at| staged.marks(call.selector, at)));
        }
    }

    marked
}

fn readers<'a>(schedule: &Schedule, marked: &'a [Vec<u32>]) -> Vec<Reader<'a>> {
    let staged = schedule.staged();
    let main = staged.tables()[0];

    range(main.nodes)
        .filter_map(|at| {
            let node = at as u32;
            let looped = schedule.scope(node);

            match (staged.strided(node), looped, staged.nodes()[at].op) {
                (Some(tape), Some(scope), _) => Some(match schedule.passed(node) {
                    Some(passed) => {
                        let table = staged.calls()[passed.call as usize].table;
                        let block = schedule.height(table as usize).block;
                        let runs = &marked[(passed.call - main.calls.0) as usize];

                        let from = runs.partition_point(|&at| at < tape.first);
                        let to = runs.partition_point(|&at| at < tape.first + tape.count);

                        Reader {
                            node,
                            table,
                            cell: passed.input,
                            looped,
                            tape,
                            origin: schedule.first_block(passed.call) * block
                                + schedule.row(passed.input),
                            block,
                            marked: Some(&runs[from..to]),
                            skipped: from as u32,
                        }
                    }
                    None => Reader {
                        node,
                        table: 0,
                        cell: node,
                        looped,
                        tape,
                        origin: schedule.start(scope) + schedule.row(node),
                        block: schedule.block(scope),
                        marked: None,
                        skipped: 0,
                    },
                }),
                (None, None, Op::Input(slot)) => Some(Reader {
                    node,
                    table: 0,
                    cell: node,
                    looped,
                    tape: Strided {
                        first: 0,
                        base: slot,
                        stride: 1,
                        count: 1,
                    },
                    origin: schedule.row(node),
                    block: 0,
                    marked: None,
                    skipped: 0,
                }),
                _ => None,
            }
        })
        .collect()
}

/// Splits `met`, emits of `reader` on rising iterations, into the longest runs
/// whose iterations, rows and rows of the other reader each step by one amount.
fn runs(reader: &Reader, met: &[Emit], mut close: impl FnMut(Run)) {
    let mut open: Option<Run> = None;
    for emit in met {
        let row = reader.row(emit.pass);
        match open
            .as_mut()
            .filter(|run| run.follows(emit.pass, row, emit.other_row))
        {
            Some(run) => run.push(emit.pass, row, emit.other_row),
            None => {
                if let Some(run) = open.replace(Run::new(emit.pass, row, emit.other_row)) {
                    close(run);
                }
            }
        }
    }

    if let Some(run) = open {
        close(run);
    }
}
