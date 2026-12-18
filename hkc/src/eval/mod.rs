// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod analyze;
mod builtins;
mod data;
mod expr;
mod fault;
mod machine;
mod native;
mod types;

pub mod assembly;
pub mod check;
pub mod layout;
pub mod prim;
pub mod schedule;
pub mod stage;
pub mod term;
pub mod value;

use std::collections::HashMap;
use std::mem;

use crate::diag::Diagnostic;
use crate::source::{FileId, SourceMap, Span};
use crate::syntax::forest::{Datum, Forest, Sym};
use crate::syntax::header::{CORE, Header, header};
use crate::syntax::reader::read;

use expr::Code;
use fault::{Error, Fault, Result};
use machine::{Cont, Frame};
use value::Value;

/// The bounds of one load or one run, the same on every machine.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// The most evaluation steps one load or run takes.
    pub steps: u64,

    /// The most items one collection holds.
    pub items: usize,

    /// The deepest evaluation nests, in steps that
    /// unfinished forms leave pending at once.
    pub depth: usize,

    /// The most cells one load or run keeps alive at once.
    pub cells: u64,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            steps: 1 << 32,
            items: 1 << 24,
            depth: 1 << 16,
            cells: 1 << 26,
        }
    }
}

/// What a circuit run produced.
#[derive(Debug)]
pub struct Run {
    /// The value of the circuit's body.
    pub value: Value,

    /// The values `publish` recorded, in order.
    pub published: Vec<Value>,

    /// The values each `hint` took, in the order the run reached them.
    pub hinted: Vec<Value>,
}

/// Why a circuit run stopped short.
#[derive(Debug)]
pub enum RunError {
    /// An `assert` or `assert=` failed, checked word arithmetic overflowed
    /// or a divisor was zero: the statement is false on these inputs.
    /// `hinted` holds the values each `hint` took before it stopped.
    Assertion {
        diagnostic: Diagnostic,
        hinted: Vec<Value>,
    },

    /// The program could not run: a type error, a bound or a limit.
    Error(Diagnostic),
}

/// The names the analyzer and the
/// macros compare against, interned once.
#[derive(Clone, Copy)]
struct Known {
    quote: Sym,
    syntax_quote: Sym,
    unquote: Sym,
    splice: Sym,
    if_: Sym,
    do_: Sym,
    def: Sym,
    let_: Sym,
    loop_: Sym,
    recur: Sym,
    fn_: Sym,
    for_: Sym,
    defmacro: Sym,
    defstruct: Sym,
    defcircuit: Sym,
    hint: Sym,
    ns: Sym,
    amp: Sym,
    as_: Sym,
    keys: Sym,
    or: Sym,
    when: Sym,
    while_: Sym,
    private: Sym,
    static_: Sym,
    secret: Sym,
    public: Sym,
    table: Sym,
    mount: Sym,
    protocol: Sym,
    args: Sym,
    pair: Sym,
    unroll: Sym,
    unsafe_: Sym,
    core: Sym,
    user: Sym,
}

impl Known {
    fn new(forest: &mut Forest) -> Option<Self> {
        Some(Self {
            quote: forest.intern("quote")?,
            syntax_quote: forest.intern("syntax-quote")?,
            unquote: forest.intern("unquote")?,
            splice: forest.intern("unquote-splicing")?,
            if_: forest.intern("if")?,
            do_: forest.intern("do")?,
            def: forest.intern("def")?,
            let_: forest.intern("let")?,
            loop_: forest.intern("loop")?,
            recur: forest.intern("recur")?,
            fn_: forest.intern("fn")?,
            for_: forest.intern("for")?,
            defmacro: forest.intern("defmacro")?,
            defstruct: forest.intern("defstruct")?,
            defcircuit: forest.intern("defcircuit")?,
            hint: forest.intern("hint")?,
            ns: forest.intern("ns")?,
            amp: forest.intern("&")?,
            as_: forest.intern("as")?,
            keys: forest.intern("keys")?,
            or: forest.intern("or")?,
            when: forest.intern("when")?,
            while_: forest.intern("while")?,
            private: forest.intern("private")?,
            static_: forest.intern("static")?,
            secret: forest.intern("secret")?,
            public: forest.intern("public")?,
            table: forest.intern("table")?,
            mount: forest.intern("mount")?,
            protocol: forest.intern("protocol")?,
            args: forest.intern("args")?,
            pair: forest.intern("pair")?,
            unroll: forest.intern("unroll")?,
            unsafe_: forest.intern("unsafe")?,
            core: forest.intern(CORE)?,
            user: forest.intern("user")?,
        })
    }

    fn special(&self, name: Sym) -> bool {
        [
            self.quote,
            self.syntax_quote,
            self.unquote,
            self.splice,
            self.if_,
            self.do_,
            self.def,
            self.let_,
            self.loop_,
            self.recur,
            self.fn_,
            self.for_,
            self.defmacro,
            self.defstruct,
            self.defcircuit,
            self.hint,
            self.ns,
        ]
        .contains(&name)
    }
}

struct Namespace {
    name: Sym,
    vars: HashMap<Sym, VarId>,
    aliases: Vec<(Sym, usize)>,
    visible: Vec<usize>,
    loaded: bool,
}

impl Namespace {
    fn new(name: Sym, loaded: bool) -> Self {
        Self {
            name,
            vars: HashMap::new(),
            aliases: Vec::new(),
            visible: Vec::new(),
            loaded,
        }
    }
}

/// The index of a var in the interpreter that interned it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct VarId(u32);

/// A top-level name: its namespace, its value once
/// defined, and the metadata its definition gave the name.
pub(crate) struct Var {
    pub(crate) ns: Sym,
    pub(crate) name: Sym,
    pub(crate) value: Option<Value>,
    pub(crate) macro_: bool,
    pub(crate) private: bool,
    pub(crate) meta: Value,
}

/// The step and live-cell count of one load or run.
pub(crate) struct Meter {
    steps: u64,
    limit: u64,
    cells: u64,
    baseline: u64,
    forest: u64,
}

impl Meter {
    pub(crate) fn charge(&mut self, steps: u64) -> Result<()> {
        let before = self.steps;

        self.steps = self.steps.saturating_add(steps);

        if self.steps > self.limit {
            return Err(Fault::Steps(self.limit).into());
        }

        match before >> 10 == self.steps >> 10 {
            true => Ok(()),
            false => self.hold(0),
        }
    }

    pub(crate) fn grow(&mut self, nodes: u64) -> Result<()> {
        self.forest = self.forest.saturating_add(nodes);

        self.hold(0)
    }

    pub(crate) fn shrink(&mut self, nodes: u64) {
        self.forest = self.forest.saturating_sub(nodes);
    }

    fn new(limits: &Limits) -> Self {
        Self {
            steps: 0,
            limit: limits.steps,
            cells: limits.cells,
            baseline: value::live_cells(),
            forest: 0,
        }
    }

    fn restart(&mut self) {
        self.steps = 0;
        self.baseline = value::live_cells();
        self.forest = 0;
    }

    fn hold(&self, more: u64) -> Result<()> {
        let held = value::live_cells()
            .saturating_sub(self.baseline)
            .saturating_add(self.forest)
            .saturating_add(more);

        match held > self.cells {
            true => Err(Fault::Cells(self.cells).into()),
            false => Ok(()),
        }
    }
}

/// A Heka evaluator, which runs programs on concrete inputs.
pub struct Interpreter {
    limits: Limits,
    forest: Forest,
    code: Code,
    known: Known,
    namespaces: Vec<Namespace>,
    vars: Vec<Var>,
    current: usize,
    core: usize,
    user: usize,
    stack: Vec<Value>,
    conts: Vec<Cont>,
    frames: Vec<Frame>,
    pool: Vec<Vec<Value>>,
    meter: Meter,
    gensyms: u64,
    published: Option<Vec<Value>>,
    hinted: Vec<Value>,
    trace: Vec<Span>,
    detail: Vec<String>,
    notes: Vec<(Span, String)>,
    overrides: Vec<layout::Override>,
    budgets: Vec<layout::Budget>,
    defined: Vec<(VarId, Span)>,
    check: Option<Box<check::Check>>,
}

impl Interpreter {
    /// Builds an interpreter whose namespace is `user`, with the prelude loaded.
    pub fn new(limits: Limits) -> core::result::Result<Self, Diagnostic> {
        let mut forest = Forest::default();

        let known = Known::new(&mut forest)
            .ok_or_else(|| Diagnostic::error(None, "prelude does not fit one interpreter"))?;

        let namespaces = vec![
            Namespace::new(known.core, true),
            Namespace::new(known.user, true),
        ];

        let mut interpreter = Self {
            limits,
            forest,
            code: Code::default(),
            known,
            namespaces,
            vars: Vec::new(),
            current: 1,
            core: 0,
            user: 1,
            stack: Vec::new(),
            conts: Vec::new(),
            frames: Vec::new(),
            pool: Vec::new(),
            meter: Meter::new(&limits),
            gensyms: 0,
            published: None,
            hinted: Vec::new(),
            trace: Vec::new(),
            detail: Vec::new(),
            notes: Vec::new(),
            overrides: Vec::new(),
            budgets: Vec::new(),
            defined: Vec::new(),
            check: None,
        };

        builtins::install(&mut interpreter)
            .map_err(|error| fault::diagnostic(&interpreter, error))?;

        Ok(interpreter)
    }

    /// Evaluates the forms of `file` in order and returns the value
    /// of the last, in `user` or in the namespace its opening `ns`
    /// form names; that form's requires must be loaded already.
    pub fn load(
        &mut self,
        sources: &SourceMap,
        file: FileId,
    ) -> core::result::Result<Value, Diagnostic> {
        let forms = read(&mut self.forest, sources, file)?;

        self.meter.restart();

        self.trace.clear();
        self.detail.clear();
        self.notes.clear();

        let declared = match forms.first() {
            Some(&first) => header(&self.forest, first)?,
            None => None,
        };

        self.current = self.user;

        let outcome = self.evaluate(&forms, declared.as_ref());
        let opened = self.current;

        if opened != self.user {
            self.namespaces[opened].loaded = outcome.is_ok();
        }

        self.current = self.user;

        outcome
    }

    /// Evaluates the forms of `file` in the loaded namespace
    /// `name`, its aliases and private vars in scope, and gives
    /// the last one's value; an `ns` form among them is refused.
    pub fn evaluate_in(
        &mut self,
        sources: &SourceMap,
        file: FileId,
        name: &str,
    ) -> core::result::Result<Value, Diagnostic> {
        let forms = read(&mut self.forest, sources, file)?;

        let declared = match forms.first() {
            Some(&first) => header(&self.forest, first)?,
            None => None,
        };

        if let Some(declared) = declared {
            return Err(Diagnostic::error(
                Some(declared.name_span),
                format!("an `ns` form opens a namespace, and these forms run in `{name}`"),
            ));
        }

        let current = self
            .namespaces
            .iter()
            .position(|namespace| namespace.loaded && self.forest.name(namespace.name) == name)
            .ok_or_else(|| Diagnostic::error(None, format!("namespace `{name}` is not loaded")))?;

        self.meter.restart();

        self.trace.clear();
        self.detail.clear();
        self.notes.clear();

        self.current = current;

        let outcome = self.evaluate(&forms, None);

        self.current = self.user;

        outcome
    }

    /// Tells whether a namespace of this name is loaded.
    pub fn has_namespace(&self, name: &str) -> bool {
        self.namespaces
            .iter()
            .any(|namespace| namespace.loaded && self.forest.name(namespace.name) == name)
    }

    /// Runs circuit `name` on values of this interpreter, binding `statics` to
    /// static parameters and `inputs` to the others, in order. A plain name
    /// resolves in `user`, then the prelude, a qualified one in any namespace.
    pub fn run(
        &mut self,
        name: &str,
        statics: &[Value],
        inputs: &[Value],
    ) -> core::result::Result<Run, RunError> {
        self.meter.restart();

        self.published = Some(Vec::new());

        self.hinted.clear();
        self.trace.clear();
        self.detail.clear();
        self.notes.clear();

        let result = machine::run(self, name, statics, inputs);
        let published = self.published.take().unwrap_or_default();
        let hinted = mem::take(&mut self.hinted);

        self.current = self.user;

        match result {
            Ok(value) => Ok(Run {
                value,
                published,
                hinted,
            }),
            Err(error)
                if matches!(
                    error.fault,
                    Fault::Assertion
                        | Fault::NotEqual
                        | Fault::WordRange { .. }
                        | Fault::DivideByZero
                ) =>
            {
                Err(RunError::Assertion {
                    diagnostic: fault::diagnostic(self, error),
                    hinted,
                })
            }
            Err(error) => Err(RunError::Error(fault::diagnostic(self, error))),
        }
    }

    /// Checks the circuit `name`, resolved as `run` resolves it,
    /// with its static parameters bound to `statics` in order,
    /// and returns the loops it found or the first rejection.
    pub fn check(
        &mut self,
        name: &str,
        statics: &[Value],
    ) -> core::result::Result<check::Checked, Diagnostic> {
        self.meter.restart();
        self.trace.clear();
        self.detail.clear();
        self.notes.clear();

        let result = machine::check(self, name, statics);

        self.current = self.user;

        result.map_err(|error| fault::diagnostic(self, error))
    }

    /// Stages the circuit `name` for `statics` after checking it as
    /// `check` does, and returns the staged graph or the first rejection.
    pub fn stage(
        &mut self,
        name: &str,
        statics: &[Value],
    ) -> core::result::Result<stage::Staged, Diagnostic> {
        self.staged(name, statics).map(|(staged, _)| staged)
    }

    /// Schedules the circuit `name` for `statics` after staging it
    /// as `stage` does, and returns the schedule with its staged graph.
    pub fn schedule(
        &mut self,
        name: &str,
        statics: &[Value],
    ) -> core::result::Result<schedule::Schedule, Diagnostic> {
        let staged = self.stage(name, statics)?;

        schedule::schedule(staged).map_err(|error| fault::diagnostic(self, error))
    }

    /// Lays out the circuit `name` for `statics` after scheduling it
    /// as `schedule` does, and returns the layout with its schedule.
    pub fn layout(
        &mut self,
        name: &str,
        statics: &[Value],
    ) -> core::result::Result<layout::Layout, Diagnostic> {
        let schedule = self.schedule(name, statics)?;

        layout::layout(schedule, &self.overrides, &self.budgets)
            .map_err(|error| fault::diagnostic(self, error))
    }

    /// Assembles the circuit `name` for `statics` after laying it out
    /// as `layout` does, its constraints labelled by spans in `sources`.
    pub fn assemble(
        &mut self,
        sources: &SourceMap,
        name: &str,
        statics: &[Value],
    ) -> core::result::Result<assembly::Assembly, Diagnostic> {
        let (staged, signature) = self.staged(name, statics)?;

        let assembled = schedule::schedule(staged)
            .and_then(|schedule| layout::layout(schedule, &self.overrides, &self.budgets))
            .and_then(|layout| assembly::assemble(layout, signature, self, sources));

        assembled.map_err(|error| fault::diagnostic(self, error))
    }

    fn staged(
        &mut self,
        name: &str,
        statics: &[Value],
    ) -> core::result::Result<(stage::Staged, check::Signature), Diagnostic> {
        self.meter.restart();
        self.trace.clear();
        self.detail.clear();
        self.notes.clear();

        let result = machine::check(self, name, statics).and_then(|mut checked| {
            let signature = mem::take(&mut checked.signature);

            stage::stage(self, &checked).map(|staged| (staged, signature))
        });

        self.current = self.user;

        result.map_err(|error| fault::diagnostic(self, error))
    }

    /// The `^{:store :views}` that the binding named at `span` carries.
    pub(crate) fn pinned(&self, span: Span) -> Option<layout::Override> {
        self.overrides
            .iter()
            .find(|pin| pin.binding == span)
            .copied()
    }

    /// Prints `value` as Heka data, writing words, field elements and
    /// records as `as` casts. The value must come from this interpreter.
    pub fn print(&self, value: &Value) -> core::result::Result<String, Diagnostic> {
        data::print(self, value).map_err(|error| fault::diagnostic(self, error))
    }

    pub(crate) fn intern(&mut self, name: &str) -> Result<Sym> {
        self.forest.intern(name).ok_or(Fault::Full.into())
    }

    pub(crate) fn charge(&mut self, steps: u64) -> Result<()> {
        self.meter.charge(steps)
    }

    pub(crate) fn check_items(&self, count: usize) -> Result<()> {
        match count > self.limits.items {
            true => Err(Fault::Items(self.limits.items as u64).into()),
            false => Ok(()),
        }
    }

    pub(crate) fn allocate(&mut self, count: usize) -> Result<()> {
        self.check_items(count)?;
        self.meter.charge(count as u64)?;
        self.meter.hold(count as u64)
    }

    pub(crate) fn var(&self, id: VarId) -> &Var {
        &self.vars[id.0 as usize]
    }

    pub(crate) fn var_mut(&mut self, id: VarId) -> &mut Var {
        &mut self.vars[id.0 as usize]
    }

    pub(crate) fn lookup(&self, ns: Option<Sym>, name: Sym) -> Option<VarId> {
        let namespace = match ns {
            Some(qualifier) => self.scope(qualifier)?,
            None => {
                return self.namespaces[self.current]
                    .vars
                    .get(&name)
                    .or_else(|| self.namespaces[self.core].vars.get(&name))
                    .copied();
            }
        };

        self.namespaces[namespace].vars.get(&name).copied()
    }

    pub(crate) fn namespace(&self, name: Sym) -> Option<usize> {
        self.namespaces
            .iter()
            .position(|namespace| namespace.name == name)
    }

    pub(crate) fn scope(&self, qualifier: Sym) -> Option<usize> {
        let current = &self.namespaces[self.current];

        match self.alias(qualifier) {
            Some(target) => Some(target),
            None if qualifier == current.name => Some(self.current),
            None if qualifier == self.known.core => Some(self.core),
            None => current
                .visible
                .iter()
                .copied()
                .find(|&index| self.namespaces[index].name == qualifier),
        }
    }

    pub(crate) fn alias(&self, name: Sym) -> Option<usize> {
        self.namespaces[self.current]
            .aliases
            .iter()
            .find(|&&(alias, _)| alias == name)
            .map(|&(_, target)| target)
    }

    pub(crate) fn define(&mut self, namespace: usize, name: Sym) -> Result<VarId> {
        if let Some(&id) = self.namespaces[namespace].vars.get(&name) {
            return Ok(id);
        }

        let id = VarId(u32::try_from(self.vars.len()).map_err(|_| Fault::Full)?);

        self.vars.push(Var {
            ns: self.namespaces[namespace].name,
            name,
            value: None,
            macro_: false,
            private: false,
            meta: Value::NIL,
        });

        self.namespaces[namespace].vars.insert(name, id);

        Ok(id)
    }

    pub(crate) fn namespace_name(&self) -> Sym {
        self.namespaces[self.current].name
    }

    fn evaluate(
        &mut self,
        forms: &[Datum],
        declared: Option<&Header>,
    ) -> core::result::Result<Value, Diagnostic> {
        for &datum in forms {
            analyze::marks(self, datum).map_err(|error| fault::diagnostic(self, error))?;
        }

        let body = match declared {
            Some(declared) => {
                self.open(declared)
                    .map_err(|error| fault::diagnostic(self, error))?;

                &forms[1..]
            }
            None => forms,
        };

        let mut last = Value::NIL;
        for &datum in body {
            last = machine::top(self, datum).map_err(|error| fault::diagnostic(self, error))?;
        }

        Ok(last)
    }

    fn open(&mut self, header: &Header) -> Result<()> {
        let mut targets = Vec::with_capacity(header.requires.len());
        let mut visible = Vec::new();

        for require in &header.requires {
            let target = self
                .namespace(require.namespace)
                .filter(|&index| self.namespaces[index].loaded)
                .ok_or_else(|| {
                    Error::from(Fault::UnknownNamespace(require.namespace)).at(require.span)
                })?;

            targets.push(target);
            visible.push(target);
            visible.extend_from_slice(&self.namespaces[target].visible);
        }

        visible.sort_unstable();
        visible.dedup();

        let mut aliases: Vec<(Sym, usize)> = Vec::new();
        for (require, &target) in header.requires.iter().zip(&targets) {
            let Some(alias) = require.alias else {
                continue;
            };

            if aliases.iter().any(|&(bound, _)| bound == alias) {
                return Err(Error::from(Fault::AliasRebound(alias)).at(require.span));
            }

            let clashes = alias == header.name
                || alias == self.known.core
                || visible
                    .iter()
                    .any(|&index| self.namespaces[index].name == alias);

            if clashes {
                return Err(Error::from(Fault::AliasClash(alias)).at(require.span));
            }

            aliases.push((alias, target));
        }

        let current = match self.namespace(header.name) {
            Some(index) => index,
            None => {
                self.namespaces.push(Namespace::new(header.name, false));
                self.namespaces.len() - 1
            }
        };

        self.namespaces[current].aliases = aliases;
        self.namespaces[current].visible = visible;
        self.current = current;

        Ok(())
    }
}
