// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

pub(crate) mod ops;

use std::fmt;
use std::mem;
use std::rc::Rc;

use crate::source::{SourceMap, Span};
use crate::syntax::forest::{Forest, Sym};

use super::expr::{Binding, Slice};
use super::fault::{Error, Fault, Result, Tag};
use super::layout::WITNESS;
use super::native::Native;
use super::prim;
use super::term::{Arg, Graph, Mark, Op, Phase, Scalar, Seed, SeedKind, Term, TermId};
use super::types::{self, Record, uint_name};
use super::value::{Field, Function, Kind, Map, Repr, Static, Value, Word, key_eq, pair};
use super::{Interpreter, Meter, VarId};

/// Most paths the copies of one unrolled loop take,
/// each one its own gate and transitions in the circuit.
pub(super) const MAX_PATHS: usize = 1024;

/// The graph a check of one circuit built, and what its run recorded
/// about loops, table calls and effects, which staging reads.
#[derive(Debug)]
pub struct Checked {
    pub(super) circuit: VarId,
    pub(super) loops: Vec<Looped>,
    pub(super) graph: Graph,
    pub(super) arms: Vec<Arm>,
    pub(super) live: Live,
    pub(super) tabled: Vec<Tabled>,
    pub(super) sites: Vec<Site>,
    pub(super) effects: Vec<Effect>,
    pub(super) args: Vec<Arg>,
    pub(super) guards: Vec<(TermId, bool)>,

    /// Parameters and published values, which staging leaves to assembly.
    pub(super) signature: Signature,
}

impl Checked {
    /// Shows a line per loop, `table` when one of its bindings is witness
    /// and `slice` when the public slice computes them all, then a line per
    /// binding, one per `recur` by the conditions on its path, and its exit.
    pub fn render<'a>(&'a self, sources: &'a SourceMap) -> Loops<'a> {
        Loops {
            checked: self,
            sources,
        }
    }

    /// Shows a line per term in the order the check built it,
    /// one per constant an operand names, then the leaves of each
    /// loop's states, of each `recur` with its conditions, and of its exit.
    pub fn render_terms(&self) -> Terms<'_> {
        Terms { checked: self }
    }
}

/// Parameters and published values of one circuit,
/// which assembly lowers and the emitted Rust takes.
#[derive(Debug, Default)]
pub(crate) struct Signature {
    /// Type and seed of each secret and public parameter in order,
    /// which the filler coerces the circuit's inputs through.
    pub(crate) params: Vec<(Value, Seed)>,

    /// Type of each published value with a Rust form, which `instance()`
    /// takes and the `ty` of its `publish` effect indexes.
    pub(crate) published: Vec<Value>,
}

/// The loops of a check, shown with the lines and columns of their spans.
pub struct Loops<'a> {
    checked: &'a Checked,
    sources: &'a SourceMap,
}

impl fmt::Display for Loops<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for looped in &self.checked.loops {
            let kind = match looped
                .bindings
                .iter()
                .any(|bound| bound.phase == Phase::Witness)
            {
                true => "table",
                false => "slice",
            };

            write!(f, "{kind} ")?;
            located(f, self.sources, looped.span)?;
            writeln!(f)?;

            for bound in &looped.bindings {
                writeln!(f, "  {} {} {}", bound.name, bound.ty, bound.phase.word())?;
            }

            for guards in looped.paths() {
                f.write_str("  recur")?;

                for (at, &(test, holds)) in guards.iter().enumerate() {
                    let word = match (at, holds) {
                        (0, true) => " when ",
                        (0, false) => " unless ",
                        (_, true) => ", when ",
                        (_, false) => ", unless ",
                    };

                    f.write_str(word)?;
                    located(f, self.sources, self.checked.graph.data(test).span)?;
                }

                writeln!(f)?;
            }

            writeln!(f, "  exit {}", looped.exit_ty)?;
        }

        Ok(())
    }
}

/// The terms of a check, its constants and its loops' leaves, one per line.
pub struct Terms<'a> {
    checked: &'a Checked,
}

impl fmt::Display for Terms<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let graph = &self.checked.graph;

        for id in graph.ids() {
            let data = graph.data(id);

            write!(f, "%{} {:?} ", id.index(), data.op)?;

            match graph.resolve(data.ty) {
                Scalar::Word(width) => f.write_str(&uint_name(width))?,
                Scalar::Field(tower) => f.write_str(tower.name())?,
                Scalar::Int(_) => f.write_str("integer")?,
            }

            write!(f, " {}", data.phase.word())?;

            for &arg in graph.args(id) {
                written(f, arg)?;
            }

            writeln!(f)?;
        }

        for (index, value) in graph.consts().iter().enumerate() {
            writeln!(f, "#{index} {value:?}")?;
        }

        for (index, looped) in self.checked.loops.iter().enumerate() {
            write!(f, "loop {index} states")?;

            for state in &looped.states {
                match state {
                    Some(id) => write!(f, " %{}", id.index())?,
                    None => f.write_str(" _")?,
                }
            }

            writeln!(f)?;

            let leaves = looped.states.len();

            for (path, guards) in looped.paths().enumerate() {
                f.write_str("  recur")?;

                conditions(f, guards)?;

                f.write_str(" ->")?;

                for &arg in &looped.nexts[path * leaves..(path + 1) * leaves] {
                    written(f, arg)?;
                }

                writeln!(f)?;
            }

            let mut start = 0;
            for &end in &looped.onward_ends {
                write!(f, "  onward {}", looped.unroll)?;

                conditions(f, &looped.onward[start..end])?;

                writeln!(f)?;

                start = end;
            }

            f.write_str("  exit")?;

            for &arg in &looped.exit {
                written(f, arg)?;
            }

            writeln!(f)?;
        }

        Ok(())
    }
}

/// A loop the check saw, as its final pass left it. Each leaf of its
/// bindings has a phase, a start and, unless it stayed static, a state
/// term, and each unrolled loop keeps the paths its first copy goes on by.
#[derive(Debug)]
pub(super) struct Looped {
    pub(super) span: Span,
    pub(super) range: (u32, u32),
    pub(super) leaves: Vec<Leaf>,
    pub(super) starts: Vec<Arg>,
    pub(super) states: Vec<Option<TermId>>,
    pub(super) guards: Vec<(TermId, bool)>,
    pub(super) ends: Vec<usize>,
    pub(super) nexts: Vec<Arg>,
    pub(super) exit: Vec<Arg>,
    pub(super) unroll: u32,
    pub(super) onward: Vec<(TermId, bool)>,
    pub(super) onward_ends: Vec<usize>,

    bindings: Vec<Bound>,
    exit_ty: String,
}

impl Looped {
    fn paths(&self) -> impl Iterator<Item = &[(TermId, bool)]> {
        let mut start = 0;

        self.ends.iter().map(move |&end| {
            let guards = &self.guards[start..end];

            start = end;

            guards
        })
    }
}

/// A loop binding as the passes of its loop settled it.
#[derive(Debug)]
struct Bound {
    name: String,
    ty: String,
    phase: Phase,
}

/// The state of one check: the graph its run builds, the arms and
/// loops in progress, the table functions, and what the end reads.
pub(crate) struct Check {
    pub(crate) graph: Graph,

    circuit: VarId,
    conditions: Vec<Condition>,
    floor: usize,
    arms: Vec<Arm>,
    calls: Vec<Call>,
    loops: Vec<Looping>,
    tables: Vec<(Rc<Function>, VarId)>,
    params: Vec<(Value, Seed)>,
    inputs: u32,
    tabled: Vec<Tabled>,
    sites: Vec<Site>,
    effects: Vec<Effect>,
    published: Vec<Value>,
    args: Vec<Arg>,
    guards: Vec<(TermId, bool)>,
    looped: Vec<Looped>,
    sinks: Vec<TermId>,
    hints: Vec<TermId>,
    names: Vec<(TermId, Sym)>,
    links: Vec<(TermId, TermId)>,
    pending: Vec<Pending>,
    exposed: Vec<(TermId, Term)>,
    scratch: Vec<Arg>,
}

impl Check {
    /// Adds a term computed from `operands`, one of them a term
    /// at least: its phase is their join, its seed the first
    /// highest one's, and a computed operand makes it computed.
    pub(crate) fn derive(
        &mut self,
        op: Op,
        ty: Scalar,
        span: Span,
        operands: &[&Value],
    ) -> Result<Term> {
        let mut lead: Option<(Phase, Seed)> = None;
        let mut computed = None;
        let mut args = mem::take(&mut self.scratch);

        args.clear();

        for &operand in operands {
            args.push(self.graph.arg(operand)?);

            let Some(term) = operand.term() else {
                continue;
            };

            let data = *self.graph.data(term.id);

            if let Some(division) = self.graph.hint_only(term.id) {
                computed.get_or_insert(division);
            }

            if lead.is_none_or(|(phase, _)| term.phase > phase) {
                lead = Some((term.phase, data.seed));
            }
        }

        let op = match (computed, op) {
            (None, op) => op,
            (Some(_), Op::Prim(name) | Op::Computed(name)) => Op::Computed(name),
            (Some(division), _) => {
                self.scratch = args;

                return Err(Error::from(Fault::HintOnly(division)).at(span));
            }
        };

        let added = match lead {
            Some((phase, seed)) => self.graph.add(op, ty, phase, span, seed, &args),
            None => Err(Fault::Form("check", "operand the compiler cannot know").into()),
        };

        self.scratch = args;

        if let (Ok(term), Op::Prim(_)) = (&added, op)
            && term.phase == Phase::Witness
            && let Some(test) = self.witness(self.floor)
        {
            self.exposed.push((term.id, test));
        }

        added
    }

    fn restore(&self) -> Restore {
        Restore {
            graph: self.graph.mark(),
            arms: self.arms.len(),
            calls: self.calls.len(),
            tabled: self.tabled.len(),
            sites: self.sites.len(),
            effects: self.effects.len(),
            args: self.args.len(),
            guards: self.guards.len(),
            looped: self.looped.len(),
            sinks: self.sinks.len(),
            hints: self.hints.len(),
            names: self.names.len(),
            links: self.links.len(),
            pending: self.pending.len(),
            exposed: self.exposed.len(),
        }
    }

    fn roll_back(&mut self, restore: Restore) {
        self.graph.rollback(restore.graph);
        self.arms.truncate(restore.arms);
        self.calls.truncate(restore.calls);
        self.tabled.truncate(restore.tabled);
        self.sites.truncate(restore.sites);
        self.effects.truncate(restore.effects);
        self.args.truncate(restore.args);
        self.guards.truncate(restore.guards);
        self.looped.truncate(restore.looped);
        self.sinks.truncate(restore.sinks);
        self.hints.truncate(restore.hints);
        self.names.truncate(restore.names);
        self.links.truncate(restore.links);
        self.pending.truncate(restore.pending);
        self.exposed.truncate(restore.exposed);
    }

    fn guarded(&mut self) -> (u32, u32) {
        let start = self.guards.len() as u32;

        let held = self.conditions[self.floor..]
            .iter()
            .map(|condition| (condition.test.id, condition.holds));

        self.guards.extend(held);

        (start, self.guards.len() as u32 - start)
    }

    fn effect(&mut self, kind: EffectKind, start: usize, span: Span, ty: Option<Value>) {
        let table = self.open_table();
        let args = (start as u32, (self.args.len() - start) as u32);
        let guards = self.guarded();

        let ty = ty.map(|ty| {
            self.published.push(ty);

            self.published.len() as u32 - 1
        });

        self.effects.push(Effect {
            kind,
            table,
            owner: None,
            args,
            guards,
            at: self.graph.len() as u32,
            span,
            ty,
        });
    }

    fn open_table(&self) -> u32 {
        self.tabled
            .iter()
            .rposition(|table| table.result.is_none())
            .map_or(0, |at| at as u32 + 1)
    }

    fn slot(&mut self, slots: u32) -> u32 {
        let count = match self.open_table() {
            0 => &mut self.inputs,
            at => &mut self.tabled[at as usize - 1].inputs,
        };

        *count += slots;

        *count - slots
    }

    fn witness(&self, from: usize) -> Option<Term> {
        self.conditions[from.min(self.conditions.len())..]
            .iter()
            .rev()
            .find(|condition| condition.test.phase == Phase::Witness)
            .map(|condition| condition.test)
    }
}

/// An arm of a selecting `if` in progress: its test and whether
/// the arm runs where it holds, the frame depth and the term the arm
/// began at, and where its table calls start in the check's list of calls.
struct Condition {
    test: Term,
    holds: bool,
    frames: usize,
    start: u32,
    calls: usize,
}

/// An arm of an `if` on a fixed test, with the range of terms the arm made.
#[derive(Clone, Copy, Debug)]
pub(super) struct Arm {
    pub(super) test: TermId,
    pub(super) holds: bool,
    pub(super) range: (u32, u32),
}

/// A table call: the table function's var, and the
/// call in the arm whose evaluation reached it.
#[derive(Clone, Copy)]
pub(crate) struct Call {
    var: VarId,
    span: Span,
}

/// A loop in progress under a check: its leaves and their state terms
/// binding after binding from `offsets`, and its `recur` values one row
/// of bindings after another, each with the conditions on its path.
struct Looping {
    bindings: Slice<Binding>,
    span: Span,
    start: u32,
    effects: usize,
    sites: usize,
    conditions: usize,
    initials: Vec<Value>,
    symbolic: bool,
    offsets: Vec<usize>,
    leaves: Vec<Leaf>,
    states: Vec<Option<TermId>>,
    recurs: Vec<Value>,
    guards: Vec<(TermId, bool)>,
    ends: Vec<usize>,
    restore: Restore,
    marker: Option<Term>,
    passes: u32,
    table: u32,
    unroll: u32,
    copy: u32,
    onward: Vec<(TermId, bool)>,
    onward_ends: Vec<usize>,
}

/// What the passes of a loop know of one numeric leaf of a binding.
#[derive(Clone, Copy, Debug)]
pub(super) struct Leaf {
    pub(super) phase: Phase,
    pub(super) kind: Kind,
}

/// The lengths of a check's lists, which a loop's passes roll back to.
#[derive(Clone, Copy)]
struct Restore {
    graph: Mark,
    arms: usize,
    calls: usize,
    tabled: usize,
    sites: usize,
    effects: usize,
    args: usize,
    guards: usize,
    looped: usize,
    sinks: usize,
    hints: usize,
    names: usize,
    links: usize,
    pending: usize,
    exposed: usize,
}

/// A table function the check met, with the range of terms
/// its body made and the leaves of its result in the argument
/// list. Its result stays empty until the body returns, which
/// is how a call from inside its own body is caught.
#[derive(Debug)]
pub(super) struct Tabled {
    pub(super) var: VarId,
    pub(super) range: (u32, u32),
    pub(super) protocol: Protocol,
    pub(super) mounted: bool,
    pub(super) results: (u32, u32),
    pub(super) native: Option<u16>,

    inputs: u32,
    types: Vec<Value>,
    result: Option<Value>,
}

/// A call of a table function and the table and loop
/// it ran in. Its arguments are leaves in the check's
/// argument list, and its results are consecutive terms.
#[derive(Clone, Copy, Debug)]
pub(super) struct Site {
    pub(super) table: u32,
    pub(super) caller: u32,
    pub(super) owner: Option<u32>,
    pub(super) args: (u32, u32),
    pub(super) results: (u32, u32),
    pub(super) guards: (u32, u32),
    pub(super) span: Span,
}

/// An assertion or a publish, with the table and loop
/// it ran in and the fixed conditions on its path.
/// The terms below `at` ran before it.
#[derive(Clone, Copy, Debug)]
pub(super) struct Effect {
    pub(super) kind: EffectKind,
    pub(super) table: u32,
    pub(super) owner: Option<u32>,
    pub(super) args: (u32, u32),
    pub(super) guards: (u32, u32),
    pub(super) at: u32,
    pub(super) span: Span,
    pub(super) ty: Option<u32>,
}

/// What an effect does with the leaves it reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum EffectKind {
    /// Holds its one bit at 1.
    Assert,

    /// Makes each leaf public, in order.
    Publish,
}

/// How the callers of table function reach it over the bus.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Protocol {
    /// `args` and `ret` services, one caller row per call.
    Args,

    /// One service carrying input then output, two caller rows per call.
    Pair,
}

/// A static operand that met a term of open width: the width
/// variable, what its type must hold, and the operation's span.
#[derive(Clone, Copy)]
struct Pending {
    var: u32,
    need: Need,
    span: Span,
}

/// What the type a width variable takes must hold.
#[derive(Clone, Copy)]
enum Need {
    /// A static integer it must fit.
    Fits(Static),

    /// A bit position below its width.
    Position(usize),
}

/// A set of the terms of a graph, one bit per term.
#[derive(Debug)]
pub(super) struct Live(Vec<u64>);

impl Live {
    pub(super) fn contains(&self, id: TermId) -> bool {
        (self.0[id.index() / 64] >> (id.index() % 64)) & 1 == 1
    }

    fn new(len: usize) -> Self {
        Self(vec![0; len.div_ceil(64)])
    }

    fn insert(&mut self, id: TermId) -> bool {
        let (word, bit) = (id.index() / 64, id.index() % 64);
        let fresh = (self.0[word] >> bit) & 1 == 0;

        self.0[word] |= 1 << bit;

        fresh
    }
}

/// How a loop starts under a check.
pub(crate) enum Entry {
    /// At compile time, on the values its bindings hold.
    Concrete,

    /// As a pass of its body on these state values.
    Pass(Vec<Value>),
}

/// What a `recur` does under a check.
pub(crate) enum Recur {
    /// The next iteration, at compile time.
    Iterate,

    /// A first pass from the loop's start, on these state values.
    Restart(Vec<Value>),

    /// The end of the arm, which this mark stands for.
    Marked(Value),

    /// The next copy of an unrolled body on the values,
    /// whose value ends the arm of the copy that recurred.
    Unrolled,
}

/// What the end of a loop's body does under a check.
pub(crate) enum Finish {
    /// Another pass, on these state values.
    Again(Vec<Value>),

    /// The loop's value.
    Done(Value),
}

/// What a call of a closure does under a check.
pub(crate) enum Called {
    /// The body, run in place on the call's arguments.
    Inline,

    /// The body of a table function met for the first time,
    /// run as its own table on these parameters, with
    /// the caller's floor of conditions to restore.
    First {
        table: usize,
        params: Vec<Value>,
        floor: usize,
    },

    /// The result of a table function checked before.
    Done(Value),
}

/// Opens a check of the circuit `circuit`. Every var whose metadata
/// says `:table` or `:mount` and holds a function becomes a table
/// function, as does every var holding a `defnative` binding.
pub(crate) fn start(interp: &mut Interpreter, circuit: VarId) {
    let (table, mount) = (interp.known.table, interp.known.mount);

    let tables = interp
        .vars
        .iter()
        .enumerate()
        .filter_map(|(index, var)| match &var.value {
            Some(Value(Repr::Fn(function)))
                if matches!(**function, Function::Native(_))
                    || marked(&var.meta, table)
                    || marked(&var.meta, mount) =>
            {
                Some((function.clone(), VarId(index as u32)))
            }
            _ => None,
        })
        .collect();

    interp.check = Some(Box::new(Check {
        graph: Graph::default(),
        circuit,
        conditions: Vec::new(),
        floor: 0,
        arms: Vec::new(),
        calls: Vec::new(),
        loops: Vec::new(),
        tables,
        params: Vec::new(),
        inputs: 0,
        tabled: Vec::new(),
        sites: Vec::new(),
        effects: Vec::new(),
        published: Vec::new(),
        args: Vec::new(),
        guards: Vec::new(),
        looped: Vec::new(),
        sinks: Vec::new(),
        hints: Vec::new(),
        names: Vec::new(),
        links: Vec::new(),
        pending: Vec::new(),
        exposed: Vec::new(),
        scratch: Vec::new(),
    }));
}

/// Settles a finished run and returns what the check found,
/// refusing a `hint` no constraint reads, a static operand its
/// width cannot hold, and a witness integer no width reached.
pub(crate) fn conclude(interp: &mut Interpreter) -> Result<Checked> {
    let check = interp.check.as_deref_mut().ok_or_else(idle)?;

    check
        .links
        .sort_unstable_by_key(|&(state, _)| state.index());

    let mut live = Live::new(check.graph.len());
    let mut work = mem::take(&mut check.sinks);

    while let Some(id) = work.pop() {
        if !live.insert(id) {
            continue;
        }

        for arg in check.graph.args(id) {
            if let Arg::Term(operand) = arg {
                work.push(*operand);
            }
        }

        let from = check
            .links
            .partition_point(|&(state, _)| state.index() < id.index());

        let sources = check.links[from..]
            .iter()
            .take_while(|&&(state, _)| state == id)
            .map(|&(_, source)| source);

        work.extend(sources);
    }

    if let Some(&hint) = check.hints.iter().find(|&&hint| !live.contains(hint)) {
        let span = check.graph.data(hint).span;
        return Err(Error::from(Fault::UnreadHint).at(span));
    }

    for pending in &check.pending {
        let fault = match (check.graph.resolve(Scalar::Int(pending.var)), pending.need) {
            (Scalar::Word(width), Need::Fits(int)) if Word::from_static(width, int).is_none() => {
                Fault::DoesNotFit {
                    value: int,
                    into: Tag::Word(width),
                }
            }
            (Scalar::Field(tower), Need::Fits(int)) if Field::from_static(tower, int).is_none() => {
                Fault::DoesNotFit {
                    value: int,
                    into: Tag::Field(tower),
                }
            }
            (Scalar::Word(width), Need::Position(at)) if at >= usize::from(width) => Fault::Index {
                index: at as u64,
                count: u64::from(width),
            },
            (Scalar::Field(tower), Need::Position(at)) if at >= tower.bits() as usize => {
                Fault::Index {
                    index: at as u64,
                    count: u64::from(tower.bits()),
                }
            }
            _ => continue,
        };

        return Err(Error::from(fault).at(pending.span));
    }

    for id in check.graph.ids() {
        let data = check.graph.data(id);

        if let (true, Phase::Witness, Scalar::Int(root)) =
            (live.contains(id), data.phase, check.graph.resolve(data.ty))
        {
            let name = check.names.iter().find_map(|&(named, name)| {
                let ty = check.graph.data(named).ty;

                (check.graph.resolve(ty) == Scalar::Int(root)).then_some(name)
            });

            return Err(Error::from(Fault::OpenWidth(name)).at(data.span));
        }
    }

    let mut inputs = Vec::new();

    let exposed = check.exposed.iter().find_map(|&(id, test)| {
        let data = check.graph.data(id);
        let checks = live.contains(id)
            && check
                .graph
                .entry(id, &mut inputs)
                .is_some_and(prim::Entry::checks);

        match (checks, data.op) {
            (true, Op::Prim(name)) => Some((name, data.span, test)),
            _ => None,
        }
    });

    if let Some((name, span, test)) = exposed {
        note(interp, test);

        return Err(Error::from(Fault::CheckedUnderWitness(name)).at(span));
    }

    Ok(Checked {
        circuit: check.circuit,
        loops: mem::take(&mut check.looped),
        graph: mem::take(&mut check.graph),
        arms: mem::take(&mut check.arms),
        live,
        tabled: mem::take(&mut check.tabled),
        sites: mem::take(&mut check.sites),
        effects: mem::take(&mut check.effects),
        args: mem::take(&mut check.args),
        guards: mem::take(&mut check.guards),
        signature: Signature {
            params: mem::take(&mut check.params),
            published: mem::take(&mut check.published),
        },
    })
}

/// Returns the stand-in a secret or public parameter holds until
/// its type, evaluated with the parameters before it, makes it terms.
pub(crate) fn placeholder(
    interp: &mut Interpreter,
    kind: SeedKind,
    name: Sym,
    span: Span,
) -> Result<Value> {
    let check = interp.check.as_deref_mut().ok_or_else(idle)?;

    let seed = Seed {
        kind,
        name: Some(name),
        span,
    };

    let var = check.graph.width()?;
    let term = check.graph.add(
        Op::Placeholder,
        Scalar::Int(var),
        Phase::Witness,
        span,
        seed,
        &[],
    )?;

    Ok(Value(Repr::Term(term)))
}

/// Opens an arm of a selecting `if` on `test`,
/// the arm that runs where `test` is `holds`.
pub(crate) fn enter_arm(interp: &mut Interpreter, test: Term, holds: bool) {
    let frames = interp.frames.len();

    if let Some(check) = interp.check.as_deref_mut() {
        let calls = check.calls.len();
        let start = check.graph.len() as u32;

        check.conditions.push(Condition {
            test,
            holds,
            frames,
            start,
            calls,
        });
    }
}

/// Closes the innermost arm and returns the table calls a witness arm made
/// since it opened. A fixed arm keeps its range of terms for the slice.
pub(crate) fn leave_arm(interp: &mut Interpreter) -> Vec<Call> {
    let Some(check) = interp.check.as_deref_mut() else {
        return Vec::new();
    };

    match check.conditions.pop() {
        Some(condition) if condition.test.phase == Phase::Witness => {
            check.calls.split_off(condition.calls)
        }
        Some(condition) => {
            check.arms.push(Arm {
                test: condition.test.id,
                holds: condition.holds,
                range: (condition.start, check.graph.len() as u32),
            });

            Vec::new()
        }
        None => Vec::new(),
    }
}

/// Refuses `op` under a witness condition, with a note
/// naming the witness value the condition reads.
pub(crate) fn exposed(interp: &mut Interpreter, op: &'static str) -> Result<()> {
    match interp
        .check
        .as_deref()
        .and_then(|check| check.witness(check.floor))
    {
        Some(test) => {
            note(interp, test);

            Err(Fault::UnderWitness(op).into())
        }
        None => Ok(()),
    }
}

/// Notes at the span of `term` its phase and the value it reads.
pub(crate) fn note(interp: &mut Interpreter, term: Term) {
    let Some(check) = interp.check.as_deref() else {
        return;
    };

    let data = *check.graph.data(term.id);

    let what = match data.seed.kind {
        SeedKind::Secret => "secret parameter",
        SeedKind::Public => "public parameter",
        SeedKind::State => "loop binding the circuit commits",
        SeedKind::Counter => "loop binding the public slice computes",
        SeedKind::Hint => "`hint`",
        SeedKind::Argument => "table parameter",
        SeedKind::Returned => "table result",
    };

    let reads = match (data.seed.kind, data.seed.name) {
        (SeedKind::Hint, _) | (_, None) => String::from(what),
        (_, Some(name)) => format!("`{}`, {what}", interp.forest.name(name)),
    };

    interp.notes.push((
        data.span,
        format!("{}: it reads {reads}", term.phase.word()),
    ));
}

/// Notes the first term among `values` when `error`
/// refuses a term: the value behind the rejection.
pub(crate) fn noted(interp: &mut Interpreter, values: &[Value], error: &Error) {
    if !refuses_term(error.fault) {
        return;
    }

    let mut first = None;
    for value in values {
        match find_term(&mut interp.meter, value, &mut Some) {
            Ok(Some(term)) => {
                first = Some(term);
                break;
            }
            Ok(None) => {}
            Err(_) => return,
        }
    }

    if let Some(term) = first {
        note(interp, term);
    }
}

/// Refuses a term where `op` needs a static `what`,
/// with a note naming the value the term reads.
pub(crate) fn needs(
    interp: &mut Interpreter,
    op: &'static str,
    what: &'static str,
    value: &Value,
) -> Result<()> {
    let Some(term) = value.term() else {
        return Ok(());
    };

    note(interp, term);

    Err(Fault::Needs {
        op,
        what,
        got: Tag::of(value),
    }
    .into())
}

/// Adds the term `op` computes from `operands`, as `Check::derive` does.
pub(crate) fn derived(
    interp: &mut Interpreter,
    op: Op,
    ty: Scalar,
    span: Span,
    operands: &[&Value],
) -> Result<Value> {
    let check = interp.check.as_deref_mut().ok_or_else(idle)?;
    let term = check.derive(op, ty, span, operands)?;

    Ok(Value(Repr::Term(term)))
}

/// Takes a call of `function` on `args`. A table function's body runs once,
/// as its own table, on the first call; every call keeps its arguments as
/// sinks, and one under a witness condition waits for the end of the `if`.
pub(crate) fn called(
    interp: &mut Interpreter,
    function: &Rc<Function>,
    args: &[Value],
    span: Span,
) -> Result<Called> {
    let Interpreter {
        check,
        meter,
        frames,
        ..
    } = interp;

    let Some(check) = check.as_deref_mut() else {
        return Ok(Called::Inline);
    };

    let Some(var) = check
        .tables
        .iter()
        .find_map(|(table, var)| Rc::ptr_eq(table, function).then_some(*var))
    else {
        return Ok(Called::Inline);
    };

    let Check {
        graph,
        conditions,
        floor,
        calls,
        sinks,
        tabled,
        ..
    } = check;

    for arg in args {
        let computed = find_term(meter, arg, &mut |term| {
            sinks.push(term.id);

            graph.hint_only(term.id)
        })?;

        if let Some(name) = computed {
            return Err(Fault::HintOnly(name).into());
        }
    }

    if let Some(condition) = conditions[*floor..]
        .iter()
        .rev()
        .find(|condition| condition.test.phase == Phase::Witness)
    {
        let site = frames
            .get(condition.frames)
            .and_then(|frame| frame.call)
            .unwrap_or(span);

        calls.push(Call { var, span: site });
    }

    let native = match &**function {
        Function::Native(native) => Some(native),
        _ => None,
    };

    let known = tabled
        .iter()
        .position(|table| match native {
            Some(native) => table.native == Some(native.at),
            None => table.var == var,
        })
        .map(|table| (table, tabled[table].result.is_some()));

    match (known, native) {
        (Some((table, true)), _) => site(interp, table, args, native, span).map(Called::Done),
        (Some((_, false)), _) => {
            Err(Fault::Form("table", "no call of itself from its own body").into())
        }
        (None, Some(native)) => {
            let table = opened(interp, var, native)?;

            site(interp, table, args, Some(native), span).map(Called::Done)
        }
        (None, None) => open(interp, var, function),
    }
}

/// Closes the table its first call opened on the value its body returned,
/// whose leaves stay live as sinks, and gives the caller back its floor.
pub(crate) fn tabled(
    interp: &mut Interpreter,
    table: usize,
    value: Value,
    args: &[Value],
    floor: usize,
    span: Span,
) -> Result<Value> {
    let Interpreter { check, meter, .. } = interp;
    let check = check.as_deref_mut().ok_or_else(idle)?;
    let end = check.graph.len() as u32;
    let start = check.args.len() as u32;

    each_leaf(meter, &value, &mut |leaf| {
        let Some(term) = leaf.term() else {
            return Ok(());
        };

        if let Some(division) = check.graph.hint_only(term.id) {
            return Err(Fault::HintOnly(division).into());
        }

        check.sinks.push(term.id);
        check.args.push(Arg::Term(term.id));

        Ok(())
    })?;

    let results = (start, check.args.len() as u32 - start);
    let opened = &mut check.tabled[table];

    opened.range.1 = end;
    opened.results = results;
    opened.result = Some(value);
    check.floor = floor;

    site(interp, table, args, None, span)
}

/// Refuses the table calls the arms of a witness `if` made: a call in
/// both arms doubles its table, a call in one lets the secret decide.
pub(crate) fn guarded(
    interp: &mut Interpreter,
    test: Term,
    then: &[Call],
    otherwise: &[Call],
    span: Span,
) -> Result<()> {
    let twice = then.iter().find_map(|call| {
        otherwise
            .iter()
            .find(|other| other.var == call.var)
            .map(|other| (*call, *other))
    });

    match (twice, then.first().or(otherwise.first())) {
        (Some((first, second)), _) => {
            let var = interp.var(first.var);
            let fault = Fault::BothArms(var.ns, var.name);

            interp.notes.push((
                first.span,
                String::from("called here when the condition holds"),
            ));
            interp
                .notes
                .push((second.span, String::from("and here when it does not")));

            note(interp, test);

            Err(Error::from(fault).at(span))
        }
        (None, Some(call)) => {
            let var = interp.var(call.var);
            let fault = Fault::WitnessCall(var.ns, var.name);

            note(interp, test);

            Err(Error::from(fault).at(call.span))
        }
        (None, None) => Ok(()),
    }
}

/// Merges the arms of a selecting `if` into one value: an arm that
/// recurred gives way to the other, or takes its place in a copy of
/// an unrolled body past the first, and two arms meet leaf by leaf.
pub(crate) fn select(
    interp: &mut Interpreter,
    test: Term,
    then: Value,
    otherwise: Value,
    span: Span,
) -> Result<Value> {
    let onward = interp
        .check
        .as_deref()
        .and_then(|check| check.loops.last())
        .is_some_and(|looping| looping.copy > 0);

    match (recurred(interp, &then), recurred(interp, &otherwise)) {
        (true, _) if onward => Ok(then),
        (false, true) if onward => Ok(otherwise),
        (true, _) => Ok(otherwise),
        (false, true) => Ok(then),
        (false, false) => merge(interp, test, &then, &otherwise, span),
    }
}

/// Starts a loop under a check: it iterates at compile time while
/// its bindings hold no term and none of them is annotated, and runs
/// passes of `unroll` copies of its body otherwise. Returns its index.
pub(crate) fn enter(
    interp: &mut Interpreter,
    bindings: Slice<Binding>,
    span: Span,
    initials: Vec<Value>,
    unroll: u32,
) -> Result<(usize, Entry)> {
    let Interpreter {
        check, code, meter, ..
    } = interp;

    let check = check.as_deref_mut().ok_or_else(idle)?;

    let symbolic = code
        .bindings(bindings)
        .iter()
        .any(|binding| binding.ty.is_some())
        || initials.iter().any(Value::holds_term);

    for (binding, initial) in code.bindings(bindings).iter().zip(&initials) {
        if let Some(name) = computed(meter, &check.graph, initial)? {
            return Err(Error::from(Fault::HintOnly(name)).at(binding.span));
        }
    }

    let index = check.loops.len();
    let restore = check.restore();
    let conditions = check.conditions.len();
    let table = check.open_table();

    check.loops.push(Looping {
        bindings,
        span,
        start: 0,
        effects: 0,
        sites: 0,
        conditions,
        initials,
        symbolic: false,
        offsets: Vec::new(),
        leaves: Vec::new(),
        states: Vec::new(),
        recurs: Vec::new(),
        guards: Vec::new(),
        ends: Vec::new(),
        restore,
        marker: None,
        passes: 0,
        table,
        unroll,
        copy: 0,
        onward: Vec::new(),
        onward_ends: Vec::new(),
    });

    match symbolic {
        true => Ok((index, Entry::Pass(start_passes(interp, index)?))),
        false => Ok((index, Entry::Concrete)),
    }
}

/// Takes a `recur` to loop `index`: at compile time it iterates or
/// restarts the loop, and in a pass it runs the body's next copy,
/// or past the last copy it records the path and ends the arm.
pub(crate) fn recur(
    interp: &mut Interpreter,
    index: usize,
    values: &mut Vec<Value>,
) -> Result<Recur> {
    let Interpreter { check, meter, .. } = interp;
    let check = check.as_deref_mut().ok_or_else(idle)?;

    if let Some(test) = check.witness(check.loops[index].conditions) {
        note(interp, test);

        return Err(Fault::UnderWitness("recur").into());
    }

    let looping = &check.loops[index];

    if !looping.symbolic {
        let conditioned = check.conditions.len() > looping.conditions;

        if !conditioned && !values.iter().any(Value::holds_term) {
            return Ok(Recur::Iterate);
        }

        let (restore, conditions) = (looping.restore, looping.conditions);

        check.roll_back(restore);
        check.conditions.truncate(conditions);

        return Ok(Recur::Restart(start_passes(interp, index)?));
    }

    let Check {
        graph,
        loops,
        conditions,
        ..
    } = check;

    for value in values.iter() {
        if let Some(name) = computed(meter, graph, value)? {
            return Err(Fault::HintOnly(name).into());
        }
    }

    let looping = &mut loops[index];
    let guards = conditions[looping.conditions..]
        .iter()
        .map(|condition| (condition.test.id, condition.holds));

    if looping.copy + 1 < looping.unroll {
        if looping.copy == 0 {
            looping.onward.extend(guards);
            looping.onward_ends.push(looping.onward.len());
        }

        looping.copy += 1;

        return Ok(Recur::Unrolled);
    }

    looping.recurs.append(values);
    looping.guards.extend(guards);
    looping.ends.push(looping.guards.len());

    if looping.unroll > 1 && looping.ends.len() > MAX_PATHS {
        return Err(Error::from(Fault::UnrollPaths(looping.unroll)).at(looping.span));
    }

    match looping.marker {
        Some(marker) => Ok(Recur::Marked(Value(Repr::Term(marker)))),
        None => Err(Fault::Progress("pass").into()),
    }
}

/// Ends copy of unrolled loop `index` past the first,
/// its value ending the arm of the copy before it.
pub(crate) fn copied(interp: &mut Interpreter, index: usize) -> Result<()> {
    let check = interp.check.as_deref_mut().ok_or_else(idle)?;
    let looping = &mut check.loops[index];

    match looping.copy.checked_sub(1) {
        Some(copy) => {
            looping.copy = copy;

            Ok(())
        }
        None => Err(Fault::Progress("copy").into()),
    }
}

/// Ends a pass of loop `index` on the value of its body: the bindings
/// join every `recur`, and the loop runs another pass until none moves.
pub(crate) fn finish(interp: &mut Interpreter, index: usize, value: Value) -> Result<Finish> {
    let check = interp.check.as_deref_mut().ok_or_else(idle)?;
    let looping = &check.loops[index];

    if !looping.symbolic {
        let bindings = looping.bindings;

        check.loops.truncate(index);

        let pinned = interp
            .code
            .bindings(bindings)
            .iter()
            .find_map(|binding| interp.pinned(binding.span));

        if let Some(pin) = pinned {
            return Err(Error::from(Fault::Form(pin.key, WITNESS)).at(pin.at));
        }

        return Ok(Finish::Done(value));
    }

    let span = looping.span;

    if settle(interp, index)? {
        return Ok(Finish::Again(pass(interp, index)?));
    }

    if recurred(interp, &value) {
        return Err(Error::from(Fault::NoExit).at(span));
    }

    pinned_states(interp, index)?;
    report(interp, index, &value)?;

    Ok(Finish::Done(value))
}

/// Records the terms of `value` whose width nothing fixed yet
/// under `name`, the name an open width error gives.
pub(crate) fn named(interp: &mut Interpreter, value: &Value, name: Option<Sym>) -> Result<()> {
    let Interpreter { check, meter, .. } = interp;

    let (Some(check), Some(name)) = (check.as_deref_mut(), name) else {
        return Ok(());
    };

    let Check { graph, names, .. } = check;

    find_term(meter, value, &mut |term| {
        if matches!(graph.resolve(term.ty), Scalar::Int(_)) {
            names.push((term.id, name));
        }

        None::<()>
    })?;

    Ok(())
}

/// Returns `value` with a term typed by what its width
/// variable resolved to, and any other value as it is.
pub(crate) fn resolved(interp: &Interpreter, value: Value) -> Value {
    match (interp.check.as_deref(), value.0) {
        (Some(check), Repr::Term(term)) => Value(Repr::Term(Term {
            ty: check.graph.resolve(term.ty),
            ..term
        })),
        (_, repr) => Value(repr),
    }
}

/// Records that bit `at` of a term of the open width `var`
/// lies below the width it takes, checked when the check ends.
pub(crate) fn position(interp: &mut Interpreter, var: u32, at: usize, span: Span) -> Result<()> {
    let check = interp.check.as_deref_mut().ok_or_else(idle)?;

    check.pending.push(Pending {
        var,
        need: Need::Position(at),
        span,
    });

    Ok(())
}

/// Tells whether a value is a number or a term: a leaf
/// a loop's state, a select or a stream may turn into terms.
fn numeric(value: &Value) -> bool {
    matches!(
        value.0,
        Repr::Int(_) | Repr::Word(_) | Repr::Field(_) | Repr::Term(_)
    )
}

/// Calls `visit` on each numeric leaf of `value` in order: list and
/// vector items, record fields and map values, a step per node.
fn each_leaf<'a>(
    meter: &mut Meter,
    value: &'a Value,
    visit: &mut impl FnMut(&'a Value) -> Result<()>,
) -> Result<()> {
    meter.charge(1)?;

    match &value.0 {
        _ if numeric(value) => visit(value),
        Repr::List(seq) | Repr::Vector(seq) => {
            for item in seq.items() {
                each_leaf(meter, item, visit)?;
            }

            Ok(())
        }
        Repr::Record(record) => {
            for field in record.fields() {
                each_leaf(meter, field, visit)?;
            }

            Ok(())
        }
        Repr::Map(map) => {
            for (_, entry) in map.entries() {
                each_leaf(meter, entry, visit)?;
            }

            Ok(())
        }
        _ => Ok(()),
    }
}

/// Calls `visit` on each term inside `value` in leaf order,
/// a step per node, past every part that holds none,
/// until it returns something, which this returns.
fn find_term<T>(
    meter: &mut Meter,
    value: &Value,
    visit: &mut impl FnMut(Term) -> Option<T>,
) -> Result<Option<T>> {
    if !value.holds_term() {
        return Ok(None);
    }

    meter.charge(1)?;

    let items: &[Value] = match &value.0 {
        Repr::Term(term) => return Ok(visit(*term)),
        Repr::List(seq) | Repr::Vector(seq) => seq.items(),
        Repr::Record(record) => record.fields(),
        Repr::Map(map) => {
            for (_, entry) in map.entries() {
                if let Some(found) = find_term(meter, entry, visit)? {
                    return Ok(Some(found));
                }
            }

            return Ok(None);
        }
        _ => return Ok(None),
    };

    for item in items {
        if let Some(found) = find_term(meter, item, visit)? {
            return Ok(Some(found));
        }
    }

    Ok(None)
}

fn computed(meter: &mut Meter, graph: &Graph, value: &Value) -> Result<Option<&'static str>> {
    find_term(meter, value, &mut |term| graph.hint_only(term.id))
}

fn open(interp: &mut Interpreter, var: VarId, function: &Rc<Function>) -> Result<Called> {
    let Function::Closure(closure) = &**function else {
        return Ok(Called::Inline);
    };

    let lambda = interp.code.lambda(closure.lambda);
    let known = &interp.known;
    let protocol = protocol(&interp.var(var).meta, known.protocol, known.pair);
    let mounted = marked(&interp.var(var).meta, known.mount);
    let check = interp.check.as_deref_mut().ok_or_else(idle)?;
    let start = check.graph.len() as u32;

    check.tabled.push(Tabled {
        var,
        range: (start, start),
        protocol,
        mounted,
        results: (0, 0),
        native: None,
        inputs: 0,
        types: Vec::new(),
        result: None,
    });

    let table = check.tabled.len() - 1;

    let mut params = Vec::with_capacity(lambda.params.len());
    for at in 0..lambda.params.len() {
        let binding = interp.code.bindings(lambda.params)[at];

        let name = match binding.name {
            Some(name) => name,
            None => interp.intern("_")?,
        };

        if binding.ty.is_none() {
            return Err(Error::from(Fault::TableParameter(name)).at(binding.span));
        }

        params.push(placeholder(interp, SeedKind::Argument, name, binding.span)?);
    }

    let check = interp.check.as_deref_mut().ok_or_else(idle)?;
    let floor = mem::replace(&mut check.floor, check.conditions.len());

    Ok(Called::First {
        table,
        params,
        floor,
    })
}

/// Opens the table of `native` on its first call, closed
/// at once, its parameter types those of its signature.
fn opened(interp: &mut Interpreter, var: VarId, native: &Native) -> Result<usize> {
    let protocol = match native.linked().protocol {
        heka_std::Protocol::Pair => Protocol::Pair,
    };

    let check = interp.check.as_deref_mut().ok_or_else(idle)?;
    let start = check.graph.len() as u32;
    let results = check.args.len() as u32;

    check.tabled.push(Tabled {
        var,
        range: (start, start),
        protocol,
        mounted: false,
        results: (results, 0),
        native: Some(native.at),
        inputs: 0,
        types: Vec::new(),
        result: Some(Value::NIL),
    });

    Ok(check.tabled.len() - 1)
}

fn site(
    interp: &mut Interpreter,
    table: usize,
    args: &[Value],
    native: Option<&Native>,
    span: Span,
) -> Result<Value> {
    let check = interp.check.as_deref().ok_or_else(idle)?;
    let start = check.args.len();
    let count = match native {
        Some(native) => native.params.items().len(),
        None => check.tabled[table].types.len(),
    };

    if args.len() != count {
        return Err(Fault::Arity {
            min: count as u32,
            max: Some(count as u32),
            got: args.len() as u32,
        }
        .into());
    }

    for (at, arg) in args.iter().enumerate() {
        let coerced = match native {
            Some(native) => types::coerce(interp, &native.params.items()[at], arg.clone())?,
            None => {
                let check = interp.check.as_deref().ok_or_else(idle)?;
                let ty = check.tabled[table].types[at].clone();

                types::coerce(interp, &ty, arg.clone())?
            }
        };

        let Interpreter { check, meter, .. } = interp;
        let Check { graph, args, .. } = check.as_deref_mut().ok_or_else(idle)?;

        each_leaf(meter, &coerced, &mut |leaf| {
            args.push(graph.arg(leaf)?);
            Ok(())
        })?;
    }

    let check = interp.check.as_deref_mut().ok_or_else(idle)?;
    let args = (start as u32, (check.args.len() - start) as u32);
    let guards = check.guarded();
    let at = check.sites.len() as u32;
    let first = check.graph.len() as u32;
    let var = check.tabled[table].var;
    let result = check.tabled[table].result.clone().unwrap_or(Value::NIL);
    let name = interp.var(var).name;

    let fresh = |interp: &mut Interpreter, ty: Scalar| -> Result<Value> {
        let check = interp.check.as_deref_mut().ok_or_else(idle)?;

        let seed = Seed {
            kind: SeedKind::Returned,
            name: Some(name),
            span,
        };

        let term = check
            .graph
            .add(Op::Returned(at), ty, Phase::Witness, span, seed, &[])?;

        Ok(Value(Repr::Term(term)))
    };

    let results = match native {
        Some(native) => types::build(interp, &native.result, &mut |interp, ty| fresh(interp, ty))?,
        None => rebuild(interp, &result, &mut |interp, leaf| match leaf.term() {
            Some(term) => fresh(interp, term.ty),
            None => Ok(leaf.clone()),
        })?,
    };

    let check = interp.check.as_deref_mut().ok_or_else(idle)?;
    let results_range = (first, check.graph.len() as u32 - first);
    let caller = check.open_table();

    check.sites.push(Site {
        table: table as u32,
        caller,
        owner: None,
        args,
        results: results_range,
        guards,
        span,
    });

    Ok(results)
}

fn zip_leaves(
    meter: &mut Meter,
    a: &Value,
    b: &Value,
    visit: &mut impl FnMut(&Value, &Value) -> Result<()>,
) -> Result<bool> {
    meter.charge(1)?;

    match (&a.0, &b.0) {
        _ if numeric(a) && numeric(b) => visit(a, b).map(|()| true),
        _ if numeric(a) || numeric(b) => Ok(false),
        (Repr::List(x), Repr::List(y)) | (Repr::Vector(x), Repr::Vector(y)) => {
            zip_all(meter, x.items(), y.items(), visit)
        }
        (Repr::Record(x), Repr::Record(y)) => match Rc::ptr_eq(x.ty(), y.ty()) {
            true => zip_all(meter, x.fields(), y.fields(), visit),
            false => Ok(false),
        },
        (Repr::Map(x), Repr::Map(y)) => {
            if x.entries().len() != y.entries().len() {
                return Ok(false);
            }

            for ((p, v), (q, w)) in x.entries().iter().zip(y.entries()) {
                if !key_eq(p, q, meter)? || !zip_leaves(meter, v, w, visit)? {
                    return Ok(false);
                }
            }

            Ok(true)
        }
        (Repr::List(_) | Repr::Vector(_) | Repr::Record(_) | Repr::Map(_), _)
        | (_, Repr::List(_) | Repr::Vector(_) | Repr::Record(_) | Repr::Map(_)) => Ok(false),
        _ => key_eq(a, b, meter),
    }
}

fn zip_all(
    meter: &mut Meter,
    xs: &[Value],
    ys: &[Value],
    visit: &mut impl FnMut(&Value, &Value) -> Result<()>,
) -> Result<bool> {
    if xs.len() != ys.len() {
        return Ok(false);
    }

    for (x, y) in xs.iter().zip(ys) {
        if !zip_leaves(meter, x, y, visit)? {
            return Ok(false);
        }
    }

    Ok(true)
}

/// Tells whether two values have one shape: the same containers
/// of the same lengths, records of one type, maps of one key order,
/// and equal values wherever no number sits.
fn same_shape(meter: &mut Meter, a: &Value, b: &Value) -> Result<bool> {
    zip_leaves(meter, a, b, &mut |_, _| Ok(()))
}

/// Rebuilds a value with each numeric leaf, in the order
/// `each_leaf` visits them, replaced by what `fill` makes of it.
fn rebuild(
    interp: &mut Interpreter,
    value: &Value,
    fill: &mut dyn FnMut(&mut Interpreter, &Value) -> Result<Value>,
) -> Result<Value> {
    match &value.0 {
        _ if numeric(value) => fill(interp, value),
        Repr::List(seq) | Repr::Vector(seq) => {
            let mut items = Vec::with_capacity(seq.items().len());
            for item in seq.items() {
                items.push(rebuild(interp, item, fill)?);
            }

            interp.allocate(items.len())?;

            match &value.0 {
                Repr::List(_) => Value::list(items),
                _ => Value::vector(items),
            }
        }
        Repr::Record(record) => {
            let mut fields = Vec::with_capacity(record.fields().len());
            for field in record.fields() {
                fields.push(rebuild(interp, field, fill)?);
            }

            interp.allocate(fields.len())?;

            Ok(Value(Repr::Record(Record::new(
                record.ty().clone(),
                fields,
            )?)))
        }
        Repr::Map(map) => {
            let mut entries = Vec::with_capacity(map.entries().len());
            for (key, entry) in map.entries() {
                entries.push((key.clone(), rebuild(interp, entry, fill)?));
            }

            interp.allocate(entries.len() * 2)?;

            Ok(Value(Repr::Map(Map::new(entries, map.meta().cloned())?)))
        }
        _ => Ok(value.clone()),
    }
}

fn scalar<'a>(
    interp: &mut Interpreter,
    kind: Kind,
    operands: impl IntoIterator<Item = &'a Value>,
    span: Span,
) -> Result<Scalar> {
    let check = interp.check.as_deref_mut().ok_or_else(idle)?;
    let Check { graph, pending, .. } = check;
    let statics = pending.len();

    let mut joined = None;
    for operand in operands {
        let var = match (&operand.0, kind) {
            (
                Repr::Term(Term {
                    ty: Scalar::Int(var),
                    ..
                }),
                _,
            ) => *var,
            (Repr::Int(int), Kind::Int) => {
                pending.push(Pending {
                    var: 0,
                    need: Need::Fits(*int),
                    span,
                });

                continue;
            }
            _ => continue,
        };

        match (kind, joined) {
            (Kind::Word(width), _) => graph.fix(var, Scalar::Word(width))?,
            (Kind::Field(tower), _) => match graph.resolve(Scalar::Int(var)) {
                Scalar::Word(1) => {}
                _ => graph.fix(var, Scalar::Field(tower))?,
            },
            (Kind::Int, Some(root)) => graph.unify(root, var)?,
            (Kind::Int, None) => joined = Some(var),
        }
    }

    let scalar = match (kind, joined) {
        (Kind::Word(width), _) => Scalar::Word(width),
        (Kind::Field(tower), _) => Scalar::Field(tower),
        (Kind::Int, Some(var)) => Scalar::Int(var),
        (Kind::Int, None) => Scalar::Int(graph.width()?),
    };

    if let Scalar::Int(var) = scalar {
        for held in &mut pending[statics..] {
            held.var = var;
        }
    }

    Ok(scalar)
}

fn idle() -> Error {
    Fault::Progress("check").into()
}

fn start_passes(interp: &mut Interpreter, index: usize) -> Result<Vec<Value>> {
    let Interpreter {
        check, code, meter, ..
    } = interp;

    let check = check.as_deref_mut().ok_or_else(idle)?;

    let Check { graph, loops, .. } = check;

    let (table, span) = (loops[index].table, loops[index].span);

    let nested = loops[..index]
        .iter()
        .any(|outer| outer.symbolic && outer.unroll > 1 && outer.table == table);

    if nested {
        return Err(Error::from(Fault::UnrollNested).at(span));
    }

    let Looping {
        bindings,
        initials,
        symbolic,
        offsets,
        leaves,
        ..
    } = &mut loops[index];

    offsets.clear();
    leaves.clear();

    for (binding, initial) in code.bindings(*bindings).iter().zip(initials.iter()) {
        offsets.push(leaves.len());

        each_leaf(meter, initial, &mut |leaf| {
            let phase = match (binding.ty.is_some(), leaf.term()) {
                (true, _) => Phase::Witness,
                (false, Some(term)) => term.phase,
                (false, None) => Phase::Static,
            };

            leaves.push(Leaf {
                phase,
                kind: kind_of(graph, leaf),
            });

            Ok(())
        })?;
    }

    offsets.push(leaves.len());

    *symbolic = true;

    pass(interp, index)
}

fn pass(interp: &mut Interpreter, index: usize) -> Result<Vec<Value>> {
    let check = interp.check.as_deref_mut().ok_or_else(idle)?;
    let looping = &check.loops[index];

    if looping.passes > 0 {
        check.roll_back(looping.restore);
    }

    let span = check.loops[index].span;

    let seed = Seed {
        kind: SeedKind::Counter,
        name: None,
        span,
    };

    let marker = check
        .graph
        .add(Op::Recurred, Scalar::Word(1), Phase::Fixed, span, seed, &[])?;

    let (effects, sites) = (check.effects.len(), check.sites.len());
    let looping = &mut check.loops[index];

    looping.start = marker.id.index() as u32;
    looping.effects = effects;
    looping.sites = sites;
    looping.marker = Some(marker);
    looping.passes += 1;
    looping.copy = 0;

    looping.recurs.clear();
    looping.guards.clear();
    looping.ends.clear();
    looping.states.clear();
    looping.onward.clear();
    looping.onward_ends.clear();

    let bindings = looping.bindings;
    let initials = mem::take(&mut looping.initials);

    let built = states(interp, index, bindings, &initials);

    if let Some(check) = interp.check.as_deref_mut() {
        check.loops[index].initials = initials;
    }

    built
}

fn states(
    interp: &mut Interpreter,
    index: usize,
    bindings: Slice<Binding>,
    initials: &[Value],
) -> Result<Vec<Value>> {
    let mut leaf = 0;
    let mut states = Vec::with_capacity(initials.len());

    for (at, initial) in initials.iter().enumerate() {
        let binding = interp.code.bindings(bindings)[at];

        let state = rebuild(interp, initial, &mut |interp, value| {
            let check = interp.check.as_deref_mut().ok_or_else(idle)?;
            let known = check.loops[index].leaves[leaf];

            leaf += 1;

            if known.phase == Phase::Static {
                check.loops[index].states.push(None);
                return Ok(value.clone());
            }

            let ty = match (known.kind, value.term()) {
                (Kind::Int, Some(start)) => start.ty,
                (Kind::Int, None) => Scalar::Int(check.graph.width()?),
                (Kind::Word(width), _) => Scalar::Word(width),
                (Kind::Field(tower), _) => Scalar::Field(tower),
            };

            let held = match (value.term(), &value.0, ty) {
                (Some(start), _, _) => unify(&mut check.graph, start.ty, ty),
                (None, Repr::Int(int), Scalar::Int(var)) => {
                    check.pending.push(Pending {
                        var,
                        need: Need::Fits(*int),
                        span: binding.span,
                    });

                    Ok(())
                }
                (None, _, _) => join_kind(&check.graph, known.kind, value).map(drop),
            };

            held.map_err(|error| error.at(binding.span))?;

            let seed = Seed {
                kind: match known.phase {
                    Phase::Witness => SeedKind::State,
                    _ => SeedKind::Counter,
                },
                name: binding.name,
                span: binding.span,
            };

            let term = check
                .graph
                .add(Op::State, ty, known.phase, binding.span, seed, &[])?;

            check.loops[index].states.push(Some(term.id));

            Ok(Value(Repr::Term(term)))
        })?;

        states.push(state);
    }

    Ok(states)
}

/// Refuses the `^{:store :views}` on each binding of loop `index`
/// that settled below witness phase, which no column holds.
fn pinned_states(interp: &Interpreter, index: usize) -> Result<()> {
    let check = interp.check.as_deref().ok_or_else(idle)?;
    let looping = &check.loops[index];

    for (at, binding) in interp.code.bindings(looping.bindings).iter().enumerate() {
        let Some(pin) = interp.pinned(binding.span) else {
            continue;
        };

        let end = looping
            .offsets
            .get(at + 1)
            .copied()
            .unwrap_or(looping.leaves.len());
        let leaves = &looping.leaves[looping.offsets[at]..end];

        if leaves.iter().any(|leaf| leaf.phase != Phase::Witness) {
            return Err(Error::from(Fault::Form(pin.key, WITNESS)).at(pin.at));
        }
    }

    Ok(())
}

/// Joins the `recur` values of the pass of loop `index` into its
/// leaves and tells whether one moved: a phase rose or a type was learned.
fn settle(interp: &mut Interpreter, index: usize) -> Result<bool> {
    let Interpreter {
        check, code, meter, ..
    } = interp;

    let check = check.as_deref_mut().ok_or_else(idle)?;

    let Check {
        graph,
        loops,
        pending,
        ..
    } = check;

    let Looping {
        bindings,
        span,
        initials,
        offsets,
        leaves,
        states,
        recurs,
        passes,
        ..
    } = &mut loops[index];

    let bindings = code.bindings(*bindings);

    let mut moved = false;
    for (at, binding) in bindings.iter().enumerate() {
        for recur in recurs.chunks(bindings.len().max(1)) {
            let mut leaf = offsets[at];

            let fits = zip_leaves(meter, &initials[at], &recur[at], &mut |start, value| {
                moved |= join_leaf(
                    graph,
                    pending,
                    &mut leaves[leaf],
                    states[leaf],
                    start,
                    value,
                    binding.span,
                )
                .map_err(|error| error.at(binding.span))?;

                leaf += 1;

                Ok(())
            })?;

            if !fits {
                return Err(Error::from(Fault::Grows(binding.name)).at(binding.span));
            }
        }
    }

    if moved && *passes as usize > 4 * leaves.len() + 1 {
        return Err(Error::from(Fault::Form("loop", "bindings that settle")).at(*span));
    }

    Ok(moved)
}

fn join_leaf(
    graph: &mut Graph,
    pending: &mut Vec<Pending>,
    known: &mut Leaf,
    state: Option<TermId>,
    start: &Value,
    value: &Value,
    span: Span,
) -> Result<bool> {
    let mut moved = false;

    let kind = join_kind(graph, known.kind, value)?;

    if kind != known.kind {
        known.kind = kind;
        moved = true;
    }

    match (state, value.term(), &value.0) {
        (Some(state), Some(term), _) => unify(graph, graph.data(state).ty, term.ty)?,
        (Some(state), None, Repr::Int(int)) => {
            if let Scalar::Int(var) = graph.resolve(graph.data(state).ty) {
                pending.push(Pending {
                    var,
                    need: Need::Fits(*int),
                    span,
                });
            }
        }
        _ => {}
    }

    let same = match (state, start.term(), value.term()) {
        (Some(state), _, Some(term)) => term.id == state,
        (None, Some(start), Some(term)) => term.id == start.id,
        (None, None, None) => equal_numbers(start, value),
        _ => false,
    };

    let rises = match value.term() {
        Some(term) => !same && term.phase > known.phase,
        None => known.phase == Phase::Static && !same,
    };

    if rises {
        known.phase = value
            .term()
            .map_or(Phase::Fixed, |term| term.phase.max(Phase::Fixed));
        moved = true;
    }

    Ok(moved)
}

fn report(interp: &mut Interpreter, index: usize, exit: &Value) -> Result<()> {
    let Interpreter {
        check,
        code,
        meter,
        forest,
        ..
    } = interp;

    let check = check.as_deref_mut().ok_or_else(idle)?;

    check.loops.truncate(index + 1);

    let Some(looping) = check.loops.pop() else {
        return Ok(());
    };

    let bindings = code.bindings(looping.bindings);
    let range = (looping.start, check.graph.len() as u32);

    let mut bounds = Vec::with_capacity(bindings.len());
    let mut starts = Vec::with_capacity(looping.leaves.len());

    for (at, binding) in bindings.iter().enumerate() {
        let (from, to) = (looping.offsets[at], looping.offsets[at + 1]);

        let mut leaf = from;
        let mut phase = Phase::Static;

        each_leaf(meter, &looping.initials[at], &mut |start| {
            phase = phase.max(match (looping.leaves[leaf].phase, start.term()) {
                (Phase::Static, Some(term)) => term.phase,
                (known, _) => known,
            });

            if let (Some(state), Some(term)) = (looping.states[leaf], start.term()) {
                check.links.push((state, term.id));
            }

            starts.push(check.graph.arg(start)?);

            leaf += 1;

            Ok(())
        })?;

        for recur in looping.recurs.chunks(bindings.len().max(1)) {
            let mut leaf = from;

            each_leaf(meter, &recur[at], &mut |value| {
                if let (Some(state), Some(term)) = (looping.states[leaf], value.term()) {
                    check.links.push((state, term.id));
                }

                leaf += 1;

                Ok(())
            })?;
        }

        let name = match binding.name {
            Some(name) => forest.name(name).to_owned(),
            None => String::from("_"),
        };

        let mut ty = String::new();
        let mut kinds = looping.leaves[from..to].iter().map(|leaf| leaf.kind);

        write_shape(&mut ty, forest, &looping.initials[at], &mut kinds);

        bounds.push(Bound { name, ty, phase });
    }

    let mut nexts = Vec::with_capacity(looping.ends.len() * looping.states.len());
    for value in &looping.recurs {
        each_leaf(meter, value, &mut |leaf| {
            nexts.push(check.graph.arg(leaf)?);

            Ok(())
        })?;
    }

    let mut leaves = Vec::new();
    let mut kinds = Vec::new();

    each_leaf(meter, exit, &mut |leaf| {
        leaves.push(check.graph.arg(leaf)?);
        kinds.push(kind_of(&check.graph, leaf));

        Ok(())
    })?;

    let mut exit_ty = String::new();

    write_shape(&mut exit_ty, forest, exit, &mut kinds.into_iter());

    check.looped.push(Looped {
        span: looping.span,
        range,
        bindings: bounds,
        leaves: looping.leaves,
        starts,
        states: looping.states,
        guards: looping.guards,
        ends: looping.ends,
        nexts,
        exit: leaves,
        unroll: looping.unroll,
        onward: looping.onward,
        onward_ends: looping.onward_ends,
        exit_ty,
    });

    let (owner, table) = (check.looped.len() as u32 - 1, check.open_table());

    for effect in &mut check.effects[looping.effects..] {
        if effect.owner.is_none() && effect.table == table {
            effect.owner = Some(owner);
        }
    }

    for site in &mut check.sites[looping.sites..] {
        if site.owner.is_none() && site.caller == table {
            site.owner = Some(owner);
        }
    }

    Ok(())
}

fn merge(interp: &mut Interpreter, test: Term, a: &Value, b: &Value, span: Span) -> Result<Value> {
    interp.charge(1)?;

    match (&a.0, &b.0) {
        _ if numeric(a) && numeric(b) => choose(interp, test, a, b, span),
        (Repr::List(x), Repr::List(y)) | (Repr::Vector(x), Repr::Vector(y))
            if x.items().len() == y.items().len() =>
        {
            let mut items = Vec::with_capacity(x.items().len());
            for (p, q) in x.items().iter().zip(y.items()) {
                items.push(merge(interp, test, p, q, span)?);
            }

            interp.allocate(items.len())?;

            match &a.0 {
                Repr::List(_) => Value::list(items),
                _ => Value::vector(items),
            }
        }
        (Repr::Record(x), Repr::Record(y)) if Rc::ptr_eq(x.ty(), y.ty()) => {
            let mut fields = Vec::with_capacity(x.fields().len());
            for (p, q) in x.fields().iter().zip(y.fields()) {
                fields.push(merge(interp, test, p, q, span)?);
            }

            interp.allocate(fields.len())?;

            Ok(Value(Repr::Record(Record::new(x.ty().clone(), fields)?)))
        }
        (Repr::Map(x), Repr::Map(y)) if x.entries().len() == y.entries().len() => {
            let mut entries = Vec::with_capacity(x.entries().len());
            for ((p, v), (q, w)) in x.entries().iter().zip(y.entries()) {
                if !key_eq(p, q, &mut interp.meter)? {
                    return Err(Fault::ArmShapes.into());
                }

                entries.push((p.clone(), merge(interp, test, v, w, span)?));
            }

            interp.allocate(entries.len() * 2)?;

            Ok(Value(Repr::Map(Map::new(entries, x.meta().cloned())?)))
        }
        (Repr::List(_) | Repr::Vector(_) | Repr::Record(_) | Repr::Map(_), _)
        | (_, Repr::List(_) | Repr::Vector(_) | Repr::Record(_) | Repr::Map(_)) => {
            Err(Fault::ArmShapes.into())
        }
        _ if numeric(a) || numeric(b) => Err(Fault::ArmShapes.into()),
        _ => match key_eq(a, b, &mut interp.meter)? {
            true => Ok(a.clone()),
            false => Err(Fault::Unselectable(Tag::of(a)).into()),
        },
    }
}

fn choose(interp: &mut Interpreter, test: Term, a: &Value, b: &Value, span: Span) -> Result<Value> {
    if a.term().is_none() && b.term().is_none() && equal_numbers(a, b) {
        return match a.0 {
            Repr::Int(_) => Ok(b.clone()),
            _ => Ok(a.clone()),
        };
    }

    let kind = pair("if", a, b)?.kind();
    let ty = scalar(interp, kind, [a, b], span)?;

    derived(
        interp,
        Op::Select,
        ty,
        span,
        &[&Value(Repr::Term(test)), a, b],
    )
}

fn recurred(interp: &Interpreter, value: &Value) -> bool {
    match (interp.check.as_deref(), value.term()) {
        (Some(check), Some(term)) => check.graph.data(term.id).op == Op::Recurred,
        _ => false,
    }
}

fn marked(meta: &Value, table: Sym) -> bool {
    let Repr::Vector(forms) = &meta.0 else {
        return false;
    };

    forms.items().iter().any(|form| match &form.0 {
        Repr::Keyword(sym) => *sym == table,
        Repr::Map(map) => map.entries().iter().any(|(key, value)| {
            matches!(key.0, Repr::Keyword(sym) if sym == table) && value.word() == Some((1, 1))
        }),
        _ => false,
    })
}

fn protocol(meta: &Value, protocol: Sym, pair: Sym) -> Protocol {
    let Repr::Vector(forms) = &meta.0 else {
        return Protocol::Args;
    };

    let paired = forms.items().iter().any(|form| match &form.0 {
        Repr::Map(map) => map.entries().iter().any(|(key, value)| {
            matches!(key.0, Repr::Keyword(sym) if sym == protocol)
                && matches!(value.0, Repr::Keyword(sym) if sym == pair)
        }),
        _ => false,
    });

    match paired {
        true => Protocol::Pair,
        false => Protocol::Args,
    }
}

fn refuses_term(fault: Fault) -> bool {
    matches!(
        fault,
        Fault::Argument {
            got: Tag::Term(..),
            ..
        } | Fault::Mismatch {
            got: Tag::Term(..),
            ..
        } | Fault::Mismatch {
            expected: Tag::Term(..),
            ..
        } | Fault::NotCallable(Tag::Term(..))
            | Fault::NoBits(Tag::Term(..))
            | Fault::Unprintable(Tag::Term(..))
            | Fault::Decides(Tag::Term(..))
            | Fault::Key(Tag::Term(..))
            | Fault::Condition(Tag::Term(..))
    )
}

fn kind_of(graph: &Graph, value: &Value) -> Kind {
    match &value.0 {
        Repr::Word(word) => Kind::Word(word.width()),
        Repr::Field(field) => Kind::Field(field.tower()),
        Repr::Term(term) => Kind::of(graph.resolve(term.ty)),
        _ => Kind::Int,
    }
}

fn join_kind(graph: &Graph, kind: Kind, value: &Value) -> Result<Kind> {
    match (&value.0, kind) {
        (Repr::Int(int), Kind::Word(width)) if Word::from_static(width, *int).is_none() => {
            return Err(Fault::DoesNotFit {
                value: *int,
                into: Tag::Word(width),
            }
            .into());
        }
        (Repr::Int(int), Kind::Field(tower)) if Field::from_static(tower, *int).is_none() => {
            return Err(Fault::DoesNotFit {
                value: *int,
                into: Tag::Field(tower),
            }
            .into());
        }
        _ => {}
    }

    match (kind, kind_of(graph, value)) {
        (Kind::Int, other) | (other, Kind::Int) => Ok(other),
        (a, b) if a == b => Ok(a),
        (a, b) => Err(Fault::Mismatch {
            expected: a.tag(),
            got: b.tag(),
        }
        .into()),
    }
}

fn unify(graph: &mut Graph, a: Scalar, b: Scalar) -> Result<()> {
    match (graph.resolve(a), graph.resolve(b)) {
        (Scalar::Int(var), other) | (other, Scalar::Int(var)) => graph.fix(var, other),
        (x, y) if x == y => Ok(()),
        (x, y) => Err(Fault::Mismatch {
            expected: Kind::of(x).tag(),
            got: Kind::of(y).tag(),
        }
        .into()),
    }
}

fn equal_numbers(a: &Value, b: &Value) -> bool {
    pair("=", a, b).is_ok_and(|pair| pair.equal() == Some(true))
}

fn write_shape(
    out: &mut String,
    forest: &Forest,
    value: &Value,
    kinds: &mut impl Iterator<Item = Kind>,
) {
    match &value.0 {
        _ if numeric(value) => match kinds.next().unwrap_or(Kind::Int) {
            Kind::Word(width) => out.push_str(&uint_name(width)),
            Kind::Field(tower) => out.push_str(tower.name()),
            Kind::Int => out.push_str("integer"),
        },
        Repr::List(seq) | Repr::Vector(seq) => {
            let start = out.len();

            let mut other = String::new();
            let mut alike = true;

            for (at, item) in seq.items().iter().enumerate() {
                if at == 0 {
                    write_shape(out, forest, item, kinds);
                    continue;
                }

                other.clear();

                write_shape(&mut other, forest, item, kinds);

                alike &= other == out[start..];
            }

            match (alike, seq.items().len()) {
                (true, count @ 1..) => {
                    out.insert(start, '[');
                    out.push(' ');
                    out.push_str(&count.to_string());
                    out.push(']');
                }
                _ => {
                    out.truncate(start);
                    out.push_str("vector");
                }
            }
        }
        Repr::Record(record) => {
            let mut skipped = String::new();

            for field in record.fields() {
                write_shape(&mut skipped, forest, field, kinds);
            }

            out.push_str(forest.name(record.ty().ns));
            out.push('/');
            out.push_str(forest.name(record.ty().name));
        }
        Repr::Map(map) => {
            let mut skipped = String::new();
            for (_, entry) in map.entries() {
                write_shape(&mut skipped, forest, entry, kinds);
            }

            out.push_str("map");
        }
        _ => out.push_str("static"),
    }
}

fn located(f: &mut fmt::Formatter<'_>, sources: &SourceMap, span: Span) -> fmt::Result {
    let at = sources.location(span.file, span.start);

    write!(f, "{}:{}:{}", sources.name(span.file), at.line, at.column)
}

fn written(f: &mut fmt::Formatter<'_>, arg: Arg) -> fmt::Result {
    match arg {
        Arg::Term(id) => write!(f, " %{}", id.index()),
        Arg::Const(index) => write!(f, " #{index}"),
    }
}

fn conditions(f: &mut fmt::Formatter<'_>, guards: &[(TermId, bool)]) -> fmt::Result {
    for &(test, holds) in guards {
        match holds {
            true => write!(f, " %{}", test.index())?,
            false => write!(f, " !%{}", test.index())?,
        }
    }

    Ok(())
}
