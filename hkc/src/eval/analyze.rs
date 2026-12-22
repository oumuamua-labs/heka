// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::source::Span;
use crate::syntax::forest::{Datum, Items, Kind, MAX_DEPTH, Quote, Sym};

use super::builtins;
use super::data;
use super::expr::{
    Bind, Binding, Capture, Clause, Def, DefKind, ExprId, Lambda, LambdaId, Marks, Node, Shape,
    Slice, StructDef,
};
use super::fault::{Error, Fault, Result, counted};
use super::layout::{Budget, Override, PINNED, Storage};
use super::machine::{apply, constant, expand_macro};
use super::prim::Need;
use super::schedule::MAX_ROWS;
use super::value::{Function, Repr, Seq, Symbol, Value};
use super::{Interpreter, Known, VarId};

/// What `:budget` takes, as its refusals name it.
const BUDGET_FORM: &str = "`{:bytes-per-row count :terms-per-cell count}`, \
                           either key or both, count 1 or more";

/// Tells why the analyzer stopped on a fault evaluation does not raise.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum AnalysisFault {
    /// Qualified symbol naming loaded namespace not required here.
    Unrequired(Sym),

    /// Private var named from another namespace, by namespace and name.
    Private(Sym, Sym),

    /// Form defining var below the top level of namespace.
    Nested(Sym),

    /// `recur` with wrong number of values.
    RecurArity { expected: u32, got: u32 },

    /// Syntax quote inside another.
    NestedQuote,

    /// Qualified symbol where local name goes.
    Qualified(Sym),

    /// Definition named with character outside printable ASCII.
    Ascii(Sym),

    /// Forms nested deeper than the analyzer allows once macros expanded.
    Nesting(u64),

    /// `hint` whose form carries no `^:unsafe`.
    UnmarkedHint,

    /// `^:unsafe` on form other than `hint`.
    StrayUnsafe,
}

impl AnalysisFault {
    /// Gives the message of the fault's diagnostic, without its notes.
    pub(crate) fn message(self, interp: &Interpreter) -> String {
        let name = |sym: Sym| interp.forest.name(sym);

        match self {
            Self::Unrequired(sym) => format!(
                "`{}` is loaded, and this namespace does not require it",
                name(sym)
            ),
            Self::Private(ns, sym) => {
                format!("`{}/{}` is private to `{}`", name(ns), name(sym), name(ns))
            }
            Self::Nested(form) => format!(
                "`{}` defines a var only at the top level of a namespace",
                name(form)
            ),
            Self::RecurArity { expected, got } => {
                format!(
                    "`recur` takes {} here, got {got}",
                    counted(expected.into(), "value")
                )
            }
            Self::NestedQuote => String::from("syntax quote inside another is not supported"),
            Self::Qualified(sym) => format!(
                "`{}` is qualified, and a local name has no namespace",
                name(sym)
            ),
            Self::Ascii(sym) => format!(
                "`{}` cannot name a definition: a definition's qualified name enters bus ids, \
                 which take printable ASCII only",
                name(sym)
            ),
            Self::Nesting(limit) => {
                format!("forms nest deeper than {limit} levels once their macros expand")
            }
            Self::UnmarkedHint => String::from(
                "`hint` leaves its value to the prover: mark the form `^:unsafe (hint ...)`, \
                 or compute the value through a primitive that fixes it",
            ),
            Self::StrayUnsafe => String::from("`^:unsafe` marks a `hint` form and nothing else"),
        }
    }
}

impl From<AnalysisFault> for Fault {
    fn from(fault: AnalysisFault) -> Self {
        Self::Analysis(fault)
    }
}

impl From<AnalysisFault> for Error {
    fn from(fault: AnalysisFault) -> Self {
        Fault::Analysis(fault).into()
    }
}

/// The next step of the analyzer.
enum Mode {
    /// A form to analyze, in tail position or not.
    Form(Datum, bool),

    /// A form of a syntax quote to template, whose
    /// gensyms sit on the gensym stack from the index.
    Template(Datum, usize),

    /// The node of a finished form, for the task on top.
    Return(ExprId),

    /// The owner of a pattern now bound, to resume.
    Bound(Owner),
}

/// What is left of a form once the form it waits for yields its node.
enum Task {
    /// The end of a form, which leaves the nesting count.
    Leave,

    /// The items of a list from `at`, their nodes on the
    /// id stack from `start`, and the node they build.
    Items {
        items: Items,
        at: usize,
        start: usize,
        build: Build,
    },

    /// An `if` chain, and the arm it waits for.
    If(Chain, Arm),

    /// A `def` waiting for its type, then its value.
    DefType {
        var: VarId,
        meta: Value,
        private: bool,
        value: Option<Datum>,
        span: Span,
    },

    /// A `def` waiting for its value.
    Def {
        var: VarId,
        meta: Value,
        private: bool,
        ty: Option<ExprId>,
        span: Span,
    },

    /// A `defmacro` or a `defcircuit` waiting for its function.
    DefFn {
        var: VarId,
        meta: Value,
        private: bool,
        kind: DefKind,
        span: Span,
    },

    /// A `defstruct` waiting for its field map, or
    /// for a family the function to its field map.
    Struct {
        var: VarId,
        ns: Sym,
        name: Sym,
        family: bool,
        private: bool,
        span: Span,
    },

    /// A binding pair waiting for the value its pattern binds.
    Pair(Pairs),

    /// A `let` waiting for its body, its binds on the bind stack from `start`.
    LetBody {
        mark: usize,
        start: usize,
        span: Span,
    },

    /// A loop binding waiting for the initial value its pattern binds.
    Init(Loop),

    /// A `loop` waiting for its body.
    LoopBody(Loop),

    /// A `:when` clause waiting for its test.
    When(For),

    /// A `:while` clause waiting for its test.
    While(For),

    /// A binding clause waiting for its collection.
    Each(For, Datum),

    /// A `for` waiting for its body.
    ForBody(For),

    /// A `fn` waiting for its body, its parameters
    /// on the binding stack from `start`.
    LambdaBody {
        start: usize,
        variadic: bool,
        span: Span,
    },

    /// A pattern step waiting for the node of a form,
    /// before the pending patterns above `base`.
    Walk {
        owner: Owner,
        base: usize,
        wait: Wait,
    },

    /// The end of a syntax quote, which forgets its gensyms.
    Quote { gensyms: usize },

    /// A templated collection waiting for the template of an item.
    Template(Templating),

    /// A form quoted inside a template, waiting for its
    /// template; its `quote` head sits at `start`.
    Quoted { start: usize, span: Span },
}

/// The node a run of analyzed items builds.
#[derive(Clone, Copy)]
enum Build {
    /// A call of the first item on the others.
    Call(Span),

    /// A list, vector or set, or a map if the shape is none.
    Collect(Option<Shape>, Span),

    /// A `recur` of the items.
    Recur(Span),

    /// A body of several forms, the last in tail position if set.
    Do(Span, bool),
}

/// An `if` chain: the `if` form of `items`, and the tests
/// and branches before it on the arm stack from `base`.
#[derive(Clone, Copy)]
struct Chain {
    items: Items,
    span: Span,
    tail: bool,
    base: usize,
}

/// The part of an `if` its chain waits for.
#[derive(Clone, Copy)]
enum Arm {
    /// Its test.
    Test,

    /// Its branch, once the test is the node.
    Then(ExprId),

    /// The other branch of the last `if` of the chain.
    Else,
}

/// The pairs of a binding vector from `at`,
/// its binds on the bind stack from `start`.
#[derive(Clone, Copy)]
struct Pairs {
    vector: Items,
    at: usize,
    start: usize,
    then: Then,
}

/// What follows the last pair of a binding vector.
#[derive(Clone, Copy)]
enum Then {
    /// The body of a `let`, whose locals end at `mark`.
    Let {
        items: Items,
        mark: usize,
        span: Span,
        tail: bool,
    },

    /// The clause of a `for` after a `:let`.
    For(For),
}

/// The bindings of a `loop` from `at`: their initial values
/// on the id stack from `inits`, their bindings from `bindings`.
#[derive(Clone, Copy)]
struct Loop {
    items: Items,
    vector: Items,
    at: usize,
    mark: usize,
    inits: usize,
    bindings: usize,
    unroll: u32,
    span: Span,
}

/// The clauses of a `for` from `at`, the
/// analyzed clauses on the clause stack from `start`.
#[derive(Clone, Copy)]
struct For {
    items: Items,
    clauses: Items,
    at: usize,
    mark: usize,
    start: usize,
    span: Span,
}

/// The parameters of a `fn` from `next`, their bindings on
/// the binding stack from `start`; the body starts at `body`.
#[derive(Clone, Copy)]
struct Params {
    items: Items,
    patterns: Items,
    fixed: usize,
    rest: bool,
    next: usize,
    start: usize,
    body: usize,
    span: Span,
}

/// The form a pattern binds for, which
/// goes on once the pattern is bound.
#[derive(Clone, Copy)]
enum Owner {
    /// The pairs of a `let` or of a `:let` clause.
    Pairs(Pairs),

    /// The bindings of a `loop`.
    Loop(Loop),

    /// The clauses of a `for`.
    Clause(For),

    /// The parameters of a `fn`.
    Params(Params),
}

/// A templated collection while its items run: a map if `shape`
/// is none, its item nodes on the id stack from `start`.
#[derive(Clone, Copy)]
struct Templating {
    shape: Option<Shape>,
    items: Items,
    at: usize,
    start: usize,
    span: Span,
    gensyms: usize,
}

/// A pattern step not begun yet. The pending steps
/// pop in the order the source writes the patterns.
enum Pending {
    /// A pattern to bind to what `source` yields, read by
    /// nodes placed at the span of the enclosing pattern.
    Bind {
        pattern: Datum,
        source: Source,
        span: Span,
    },

    /// The end of a parameter's pattern, which builds its
    /// binding from the binds on the bind stack from `start`.
    Close {
        binding: Binding,
        start: usize,
        target: Target,
    },
}

/// The part of the value in a slot that a pattern binds.
#[derive(Clone, Copy)]
enum Source {
    /// Item `index` of the value in a slot.
    Item(u32, u32),

    /// The items of the value in a slot from `index` on.
    Rest(u32, u32),

    /// The whole value in a slot, for `:as`.
    Whole(u32),

    /// The value at a key, or the value of the default form.
    Key {
        slot: u32,
        key: Key,
        default: Option<Datum>,
    },
}

/// A key as a map pattern names it.
#[derive(Clone, Copy)]
enum Key {
    /// A form that yields the key.
    Form(Datum),

    /// The keyword of a name in `:keys`.
    Name(Sym),
}

/// Where the binding of a parameter goes.
#[derive(Clone, Copy)]
enum Target {
    /// Onto the binding stack: a `fn` parameter or a loop binding.
    Bindings,

    /// Into an `Each` clause over the collection node.
    Each(ExprId),
}

/// A pattern step waiting for the node of a form.
#[derive(Clone, Copy)]
enum Wait {
    /// The key of a map entry, then its default if any.
    Key {
        pattern: Datum,
        slot: u32,
        default: Option<Datum>,
        span: Span,
    },

    /// The default of a map entry, once its key is the node.
    Default {
        pattern: Datum,
        slot: u32,
        key: ExprId,
        span: Span,
    },

    /// The type annotation of a pattern.
    Type { pattern: Datum, fill: Fill },
}

/// What fills the slot of a pattern.
#[derive(Clone, Copy)]
enum Fill {
    /// The value of a node, stored in a fresh slot.
    Node(ExprId),

    /// A value from outside the frame, in the slot if given:
    /// an argument, a loop value or an item of a `for`.
    Param(Option<u32>, Target),
}

/// What the analyzer knows about one `fn` it is inside:
/// the visible locals, the frame size, the captures and the recur arities.
struct Scope {
    locals: Vec<(Sym, u32)>,
    slots: u32,
    captures: Vec<Capture>,
    this: Option<Sym>,
    recur: Vec<u32>,
}

impl Scope {
    fn new(this: Option<Sym>, arity: Option<u32>) -> Self {
        Self {
            locals: Vec::new(),
            slots: arity.unwrap_or(0),
            captures: Vec::new(),
            this,
            recur: arity.into_iter().collect(),
        }
    }

    fn find(&self, name: Sym) -> Option<u32> {
        self.locals
            .iter()
            .rev()
            .find(|(local, _)| *local == name)
            .map(|&(_, slot)| slot)
    }

    fn capture(&mut self, source: Capture) -> Result<u32> {
        let index = match self.captures.iter().position(|&known| known == source) {
            Some(index) => index,
            None => {
                self.captures.push(source);
                self.captures.len() - 1
            }
        };

        u32::try_from(index).map_err(|_| Fault::Full.into())
    }
}

/// The pass from forms of the interpreter's forest to nodes of
/// its code arena, one top-level form at a time. Forms nest on
/// its task stack, at most `MAX_DEPTH` deep once macros expand.
struct Analyzer<'a> {
    interp: &'a mut Interpreter,
    known: Known,
    scopes: Vec<Scope>,
    tasks: Vec<Task>,
    pending: Vec<Pending>,
    ids: Vec<ExprId>,
    binds: Vec<Bind>,
    bindings: Vec<Binding>,
    clauses: Vec<Clause>,
    arms: Vec<(ExprId, ExprId, Span)>,
    gensyms: Vec<(Sym, Sym)>,
    nesting: u16,
    scratch: String,
}

impl<'a> Analyzer<'a> {
    fn new(interp: &'a mut Interpreter) -> Self {
        let known = interp.known;

        Self {
            interp,
            known,
            scopes: vec![Scope::new(None, None)],
            tasks: Vec::new(),
            pending: Vec::new(),
            ids: Vec::new(),
            binds: Vec::new(),
            bindings: Vec::new(),
            clauses: Vec::new(),
            arms: Vec::new(),
            gensyms: Vec::new(),
            nesting: 0,
            scratch: String::new(),
        }
    }

    fn run(&mut self, datum: Datum) -> Result<ExprId> {
        let mut mode = Mode::Form(datum, false);

        loop {
            mode = match mode {
                Mode::Form(datum, tail) => self.enter(datum, tail)?,
                Mode::Template(datum, gensyms) => self.template(datum, gensyms)?,
                Mode::Bound(owner) => self.proceed(owner)?,
                Mode::Return(id) => match self.tasks.pop() {
                    Some(task) => self.resume(task, id)?,
                    None => return Ok(id),
                },
            };
        }
    }

    fn enter(&mut self, datum: Datum, tail: bool) -> Result<Mode> {
        let datum = self.expand(datum)?;
        let span = self.interp.forest.span(datum);

        if !self.atom(datum) {
            if self.nesting == MAX_DEPTH {
                return Err(fail(AnalysisFault::Nesting(u64::from(MAX_DEPTH)), span));
            }

            self.nesting += 1;

            self.tasks.push(Task::Leave);
        }

        self.analyze(datum, span, tail)
    }

    fn resume(&mut self, task: Task, id: ExprId) -> Result<Mode> {
        match task {
            Task::Leave => {
                self.nesting -= 1;

                Ok(Mode::Return(id))
            }
            Task::Items {
                items,
                at,
                start,
                build,
            } => {
                self.ids.push(id);

                self.next_item(items, at + 1, start, build)
            }
            Task::If(chain, arm) => self.arm(chain, arm, id),
            Task::DefType {
                var,
                meta,
                private,
                value,
                span,
            } => self.def_value(var, meta, private, Some(id), value, span),
            Task::Def {
                var,
                meta,
                private,
                ty,
                span,
            } => {
                let def = Def {
                    var,
                    value: Some(id),
                    ty,
                    kind: DefKind::Value,
                    meta,
                    private,
                };

                self.def_node(def, span)
            }
            Task::DefFn {
                var,
                meta,
                private,
                kind,
                span,
            } => {
                let def = Def {
                    var,
                    value: Some(id),
                    ty: None,
                    kind,
                    meta,
                    private,
                };

                self.def_node(def, span)
            }
            Task::Struct {
                var,
                ns,
                name,
                family,
                private,
                span,
            } => {
                let index = self.interp.code.add_struct(StructDef {
                    var,
                    ns,
                    name,
                    fields: id,
                    family,
                    private,
                })?;

                self.push(Node::Struct(index), span).map(Mode::Return)
            }
            Task::Pair(mut pairs) => {
                let pattern = self.item(pairs.vector, pairs.at);

                pairs.at += 2;

                self.bind_pattern(Owner::Pairs(pairs), pattern, Fill::Node(id))
            }
            Task::LetBody { mark, start, span } => self.let_end(mark, start, span, id),
            Task::Init(mut frame) => {
                let pattern = self.item(frame.vector, frame.at);
                let fill = Fill::Param(None, Target::Bindings);

                self.ids.push(id);

                frame.at += 2;

                self.bind_pattern(Owner::Loop(frame), pattern, fill)
            }
            Task::LoopBody(frame) => self.loop_end(frame, id),
            Task::When(frame) => {
                self.clauses.push(Clause::When(id));

                self.clause(frame)
            }
            Task::While(frame) => {
                self.clauses.push(Clause::While(id));

                self.clause(frame)
            }
            Task::Each(frame, pattern) => {
                let fill = Fill::Param(None, Target::Each(id));

                self.bind_pattern(Owner::Clause(frame), pattern, fill)
            }
            Task::ForBody(frame) => self.for_end(frame, id),
            Task::LambdaBody {
                start,
                variadic,
                span,
            } => self.lambda_end(start, variadic, span, id),
            Task::Walk { owner, base, wait } => {
                let need = self.take(wait, id, base)?;

                Ok(self.walked(owner, base, need))
            }
            Task::Quote { gensyms } => {
                self.gensyms.truncate(gensyms);

                Ok(Mode::Return(id))
            }
            Task::Template(templating) => self.template_item(templating, id),
            Task::Quoted { start, span } => {
                self.ids.push(id);

                let node = self.collection(Some(Shape::List), start, span)?;

                self.ids.truncate(start);

                Ok(Mode::Return(node))
            }
        }
    }

    fn proceed(&mut self, owner: Owner) -> Result<Mode> {
        match owner {
            Owner::Pairs(pairs) => self.pair(pairs),
            Owner::Loop(frame) => self.init(frame),
            Owner::Clause(frame) => self.clause(frame),
            Owner::Params(frame) => self.param(frame),
        }
    }

    fn analyze(&mut self, datum: Datum, span: Span, tail: bool) -> Result<Mode> {
        let hint = self.head(datum) == Some(self.known.hint);

        if hint && !self.marked(datum)? {
            return Err(fail(AnalysisFault::UnmarkedHint, span));
        }

        match self.interp.forest.kind(datum) {
            Kind::Symbol(sym) => self.symbol(sym, span).map(Mode::Return),
            Kind::List(items) => self.list(items, span, tail),
            Kind::Vector(items) => self.items(items, 0, Build::Collect(Some(Shape::Vector), span)),
            Kind::Set(items) => self.items(items, 0, Build::Collect(Some(Shape::Set), span)),
            Kind::Map(items) => self.items(items, 0, Build::Collect(None, span)),
            Kind::AnonFn(items) => self.anon_fn(items, span),
            Kind::Quoted(Quote::Syntax, inner) => Ok(self.syntax_quote(inner)),
            Kind::Quoted(Quote::Unquote | Quote::Splice, _) => Err(fail(Fault::Unquote, span)),
            Kind::Quoted(Quote::Plain, inner) => self.constant(inner, span),
            Kind::Nil | Kind::Bool(_) | Kind::Int(_) | Kind::Str(_) | Kind::Keyword(_) => {
                self.constant(datum, span)
            }
        }
    }

    fn expand(&mut self, mut datum: Datum) -> Result<Datum> {
        while let Some(var) = self.macro_var(datum)? {
            let span = self.interp.forest.span(datum);

            self.interp.charge(1)?;

            datum = expand_macro(self.interp, var, datum, span)?;
        }

        Ok(datum)
    }

    fn macro_var(&mut self, datum: Datum) -> Result<Option<VarId>> {
        let Kind::List(items) = self.interp.forest.kind(datum) else {
            return Ok(None);
        };

        let Some(&head) = self.interp.forest.items(items).first() else {
            return Ok(None);
        };

        let Kind::Symbol(sym) = self.interp.forest.kind(head) else {
            return Ok(None);
        };

        let (ns, name) = self.split(sym)?;

        if ns.is_none() && (self.known.special(name) || self.visible(name)) {
            return Ok(None);
        }

        match self.interp.lookup(ns, name) {
            Some(var) if self.interp.var(var).macro_ => self
                .accessible(var, self.interp.forest.span(head))
                .map(Some),
            _ => Ok(None),
        }
    }

    fn symbol(&mut self, sym: Sym, span: Span) -> Result<ExprId> {
        let (ns, name) = self.split(sym)?;

        if ns.is_none()
            && let Some(node) = self.local(name)?
        {
            return self.push(node, span);
        }

        if ns.is_none() && name == self.known.hint {
            return Err(fail(Fault::Form("hint", "to head its own form"), span));
        }

        match self.interp.lookup(ns, name) {
            Some(var) => {
                let var = self.accessible(var, span)?;

                self.push(Node::Global(var), span)
            }
            None => Err(fail(self.unresolved(sym, ns), span)),
        }
    }

    fn list(&mut self, items: Items, span: Span, tail: bool) -> Result<Mode> {
        let Some(&head) = self.interp.forest.items(items).first() else {
            let empty = Value(Repr::List(Seq::new(Vec::new(), None)?));

            return self.push(Node::Const(empty), span).map(Mode::Return);
        };

        if let Kind::Symbol(sym) = self.interp.forest.kind(head)
            && self.known.special(sym)
        {
            return self.special(sym, items, span, tail);
        }

        self.items(items, 0, Build::Call(span))
    }

    fn special(&mut self, head: Sym, items: Items, span: Span, tail: bool) -> Result<Mode> {
        let known = self.known;
        let count = self.count(items);

        match head {
            _ if self.nesting > 1
                && [known.def, known.defmacro, known.defcircuit, known.defstruct]
                    .contains(&head) =>
            {
                Err(fail(AnalysisFault::Nested(head), span))
            }
            _ if head == known.quote => match count {
                2 => self.constant(self.item(items, 1), span),
                _ => Err(fail(Fault::Form("quote", "one form"), span)),
            },
            _ if head == known.syntax_quote => match count {
                2 => Ok(self.syntax_quote(self.item(items, 1))),
                _ => Err(fail(Fault::Form("syntax-quote", "one form"), span)),
            },
            _ if head == known.unquote || head == known.splice => Err(fail(Fault::Unquote, span)),
            _ if head == known.if_ => self.if_(items, span, tail),
            _ if head == known.do_ => self.body(items, 1, span, tail),
            _ if head == known.def => self.def(items, span),
            _ if head == known.let_ => self.let_(items, span, tail),
            _ if head == known.loop_ => self.loop_(items, span),
            _ if head == known.recur => self.recur(items, span, tail),
            _ if head == known.fn_ => self.fn_(items, span),
            _ if head == known.for_ => self.for_(items, span),
            _ if head == known.defmacro => self.defn(items, span, DefKind::Macro),
            _ if head == known.defcircuit => self.defn(items, span, DefKind::Circuit),
            _ if head == known.defstruct => self.defstruct(items, span),
            _ if head == known.hint => self.hint(items, span),
            _ if head == known.ns => Err(fail(
                Fault::Form("ns", "to be the first form of its file"),
                span,
            )),
            _ => Err(fail(Fault::Unknown(head), span)),
        }
    }

    fn if_(&mut self, items: Items, span: Span, tail: bool) -> Result<Mode> {
        let base = self.arms.len();

        self.chain(Chain {
            items,
            span,
            tail,
            base,
        })
    }

    fn chain(&mut self, chain: Chain) -> Result<Mode> {
        if !(3..=4).contains(&self.count(chain.items)) {
            return Err(fail(
                Fault::Form("if", "test, branch and optional other branch"),
                chain.span,
            ));
        }

        self.tasks.push(Task::If(chain, Arm::Test));

        Ok(Mode::Form(self.item(chain.items, 1), false))
    }

    fn arm(&mut self, chain: Chain, arm: Arm, id: ExprId) -> Result<Mode> {
        match arm {
            Arm::Test => {
                self.tasks.push(Task::If(chain, Arm::Then(id)));

                Ok(Mode::Form(self.item(chain.items, 2), chain.tail))
            }
            Arm::Then(test) => {
                self.arms.push((test, id, chain.span));

                self.otherwise(chain)
            }
            Arm::Else => self.if_end(id, chain.base),
        }
    }

    fn otherwise(&mut self, chain: Chain) -> Result<Mode> {
        if self.count(chain.items) == 3 {
            let nil = self.push(Node::Const(Value::NIL), chain.span)?;
            return self.if_end(nil, chain.base);
        }

        let other = self.expand(self.item(chain.items, 3))?;

        match self.chained(other) {
            Some(items) => {
                let span = self.interp.forest.span(other);

                self.chain(Chain {
                    items,
                    span,
                    ..chain
                })
            }
            None => {
                self.tasks.push(Task::If(chain, Arm::Else));

                Ok(Mode::Form(other, chain.tail))
            }
        }
    }

    fn if_end(&mut self, otherwise: ExprId, base: usize) -> Result<Mode> {
        let mut node = otherwise;
        while self.arms.len() > base
            && let Some((test, then, span)) = self.arms.pop()
        {
            node = self.push(Node::If(test, then, node), span)?;
        }

        Ok(Mode::Return(node))
    }

    fn chained(&self, datum: Datum) -> Option<Items> {
        let Kind::List(items) = self.interp.forest.kind(datum) else {
            return None;
        };

        let &head = self.interp.forest.items(items).first()?;

        match self.interp.forest.kind(head) {
            Kind::Symbol(sym) if sym == self.known.if_ => Some(items),
            _ => None,
        }
    }

    fn def(&mut self, items: Items, span: Span) -> Result<Mode> {
        let value = match self.count(items) {
            2 => None,
            3 => Some(self.item(items, 2)),
            4 if matches!(self.interp.forest.kind(self.item(items, 2)), Kind::Str(_)) => {
                Some(self.item(items, 3))
            }
            _ => {
                return Err(fail(Fault::Form("def", "name and an optional value"), span));
            }
        };

        let (var, meta, ty, private) = self.definition(self.item(items, 1), false, span)?;

        match ty {
            Some(ty) => {
                self.tasks.push(Task::DefType {
                    var,
                    meta,
                    private,
                    value,
                    span,
                });

                Ok(Mode::Form(ty, false))
            }
            None => self.def_value(var, meta, private, None, value, span),
        }
    }

    fn def_value(
        &mut self,
        var: VarId,
        meta: Value,
        private: bool,
        ty: Option<ExprId>,
        value: Option<Datum>,
        span: Span,
    ) -> Result<Mode> {
        match value {
            Some(value) => {
                self.tasks.push(Task::Def {
                    var,
                    meta,
                    private,
                    ty,
                    span,
                });

                Ok(Mode::Form(value, false))
            }
            None => {
                let def = Def {
                    var,
                    value: None,
                    ty,
                    kind: DefKind::Value,
                    meta,
                    private,
                };

                self.def_node(def, span)
            }
        }
    }

    fn def_node(&mut self, def: Def, span: Span) -> Result<Mode> {
        let index = self.interp.code.add_def(def)?;

        self.push(Node::Def(index), span).map(Mode::Return)
    }

    fn defn(&mut self, items: Items, span: Span, kind: DefKind) -> Result<Mode> {
        let form = match kind {
            DefKind::Macro => "defmacro",
            _ => "defcircuit",
        };

        let params = match self.interp.forest.kind(self.item_or(items, 2)?) {
            Kind::Str(_) => 3,
            _ => 2,
        };

        if self.count(items) <= params {
            return Err(fail(
                Fault::Form(form, "name, parameter vector and body"),
                span,
            ));
        }

        let name = self.item(items, 1);

        let (var, meta, ty, private) = self.definition(name, kind == DefKind::Circuit, span)?;

        self.untyped(form, ty)?;

        let local = self.local_name(name)?;

        self.tasks.push(Task::DefFn {
            var,
            meta,
            private,
            kind,
            span,
        });

        self.lambda(Some(local), items, params, span)
    }

    fn defstruct(&mut self, items: Items, span: Span) -> Result<Mode> {
        let count = self.count(items);

        if !(3..=4).contains(&count) {
            return Err(fail(
                Fault::Form("defstruct", "name, optional parameters and field map"),
                span,
            ));
        }

        let name = self.item(items, 1);

        let (var, _, ty, private) = self.definition(name, false, span)?;

        self.untyped("defstruct", ty)?;

        let local = self.local_name(name)?;
        let ns = self.interp.namespace_name();
        let family = count == 4;

        self.tasks.push(Task::Struct {
            var,
            ns,
            name: local,
            family,
            private,
            span,
        });

        match family {
            true => self.lambda(None, items, 2, span),
            false => Ok(Mode::Form(self.item(items, 2), false)),
        }
    }

    fn let_(&mut self, items: Items, span: Span, tail: bool) -> Result<Mode> {
        let vector = self.binding_vector(items, "let", span)?;
        let mark = self.scope().locals.len();

        self.pair(Pairs {
            vector,
            at: 0,
            start: self.binds.len(),
            then: Then::Let {
                items,
                mark,
                span,
                tail,
            },
        })
    }

    fn pair(&mut self, pairs: Pairs) -> Result<Mode> {
        if pairs.at < self.count(pairs.vector) {
            self.tasks.push(Task::Pair(pairs));

            return Ok(Mode::Form(self.item(pairs.vector, pairs.at + 1), false));
        }

        match pairs.then {
            Then::Let {
                items,
                mark,
                span,
                tail,
            } => {
                self.tasks.push(Task::LetBody {
                    mark,
                    start: pairs.start,
                    span,
                });

                self.body(items, 2, span, tail)
            }
            Then::For(frame) => {
                let binds = self.interp.code.add_binds(&self.binds[pairs.start..])?;

                self.binds.truncate(pairs.start);
                self.clauses.push(Clause::Let(binds));

                Ok(Mode::Bound(Owner::Clause(frame)))
            }
        }
    }

    fn let_end(&mut self, mark: usize, start: usize, span: Span, body: ExprId) -> Result<Mode> {
        self.scope_mut().locals.truncate(mark);

        let binds = self.interp.code.add_binds(&self.binds[start..])?;

        self.binds.truncate(start);

        self.push(Node::Let(binds, body), span).map(Mode::Return)
    }

    fn loop_(&mut self, items: Items, span: Span) -> Result<Mode> {
        let vector = self.binding_vector(items, "loop", span)?;
        let unroll = self.unroll(self.item_or(items, 1)?)?;

        self.init(Loop {
            items,
            vector,
            at: 0,
            mark: self.scope().locals.len(),
            inits: self.ids.len(),
            bindings: self.bindings.len(),
            unroll,
            span,
        })
    }

    fn init(&mut self, frame: Loop) -> Result<Mode> {
        if frame.at == self.count(frame.vector) {
            self.scope_mut().recur.push((frame.at / 2) as u32);
            self.tasks.push(Task::LoopBody(frame));

            return self.body(frame.items, 2, frame.span, true);
        }

        self.tasks.push(Task::Init(frame));

        Ok(Mode::Form(self.item(frame.vector, frame.at + 1), false))
    }

    fn loop_end(&mut self, frame: Loop, body: ExprId) -> Result<Mode> {
        let scope = self.scope_mut();

        scope.recur.pop();
        scope.locals.truncate(frame.mark);

        let inits = self.interp.code.add_exprs(&self.ids[frame.inits..])?;
        let slots = self
            .interp
            .code
            .add_bindings(&self.bindings[frame.bindings..])?;

        self.ids.truncate(frame.inits);
        self.bindings.truncate(frame.bindings);

        self.push(Node::Loop(inits, slots, body, frame.unroll), frame.span)
            .map(Mode::Return)
    }

    fn recur(&mut self, items: Items, span: Span, tail: bool) -> Result<Mode> {
        let Some(&expected) = self.scope().recur.last().filter(|_| tail) else {
            return Err(fail(Fault::TailRecur, span));
        };

        let got = (self.count(items) - 1) as u32;

        if got != expected {
            return Err(fail(AnalysisFault::RecurArity { expected, got }, span));
        }

        self.items(items, 1, Build::Recur(span))
    }

    fn hint(&mut self, items: Items, span: Span) -> Result<Mode> {
        if self.count(items) != 2 {
            return Err(fail(Fault::Form("hint", "one form"), span));
        }

        let start = self.ids.len();
        let callee = Value::func(Function::Builtin(&builtins::HINT));
        let callee = self.push(Node::Const(callee), span)?;

        self.ids.push(callee);

        self.next_item(items, 1, start, Build::Call(span))
    }

    fn fn_(&mut self, items: Items, span: Span) -> Result<Mode> {
        let named = matches!(
            self.interp.forest.kind(self.item_or(items, 1)?),
            Kind::Symbol(_)
        );

        let (name, params) = match named {
            true => (Some(self.local_name(self.item(items, 1))?), 2),
            false => (None, 1),
        };

        self.lambda(name, items, params, span)
    }

    fn lambda(
        &mut self,
        name: Option<Sym>,
        items: Items,
        params: usize,
        span: Span,
    ) -> Result<Mode> {
        let vector = self.item_or(items, params)?;

        let Kind::Vector(patterns) = self.interp.forest.kind(vector) else {
            return Err(fail(Fault::Form("fn", "vector of parameters"), span));
        };

        let count = self.count(patterns);
        let amp = (0..count).find(|&at| self.is_amp(self.item(patterns, at)));

        let (fixed, rest) = match amp {
            Some(at) if at + 2 == count => (at, true),
            Some(_) => return Err(fail(Fault::Form("fn", "one parameter after `&`"), span)),
            None => (count, false),
        };

        let arity = u32::try_from(fixed + usize::from(rest)).map_err(|_| Fault::Full)?;

        self.scopes.push(Scope::new(name, Some(arity)));

        self.param(Params {
            items,
            patterns,
            fixed,
            rest,
            next: 0,
            start: self.bindings.len(),
            body: params + 1,
            span,
        })
    }

    fn param(&mut self, mut frame: Params) -> Result<Mode> {
        if frame.next == frame.fixed + usize::from(frame.rest) {
            self.tasks.push(Task::LambdaBody {
                start: frame.start,
                variadic: frame.rest,
                span: frame.span,
            });

            return self.body(frame.items, frame.body, frame.span, true);
        }

        let at = match frame.next < frame.fixed {
            true => frame.next,
            false => frame.fixed + 1,
        };

        let pattern = self.item(frame.patterns, at);
        let fill = Fill::Param(Some(frame.next as u32), Target::Bindings);

        frame.next += 1;

        self.bind_pattern(Owner::Params(frame), pattern, fill)
    }

    fn lambda_end(
        &mut self,
        start: usize,
        variadic: bool,
        span: Span,
        body: ExprId,
    ) -> Result<Mode> {
        let scope = self.scopes.pop().ok_or(Fault::Full)?;

        let lambda = Lambda {
            params: self.interp.code.add_bindings(&self.bindings[start..])?,
            variadic,
            slots: scope.slots,
            captures: self.interp.code.add_captures(&scope.captures)?,
            body,
            span,
        };

        self.bindings.truncate(start);

        let lambda = self.interp.code.add_lambda(lambda)?;

        self.push(Node::Fn(lambda), span).map(Mode::Return)
    }

    fn anon_fn(&mut self, items: Items, span: Span) -> Result<Mode> {
        let (count, rest) = data::percents(&self.interp.forest, items);
        let arity = count + u32::from(rest);

        let body: Vec<Datum> = self.interp.forest.items(items).to_vec();
        let call = self
            .interp
            .forest
            .list(&body, span)
            .map_err(|error| fail(Fault::Syntax(error), span))?;

        self.scopes.push(Scope::new(None, Some(arity)));

        let start = self.bindings.len();
        let destructure = self.interp.code.add_binds(&[])?;

        for slot in 0..count {
            let name = self.interp.intern(&format!("%{}", slot + 1))?;
            self.scope_mut().locals.push((name, slot));

            self.bindings.push(Binding {
                slot,
                ty: None,
                destructure,
                span,
                name: Some(name),
                marks: Marks::default(),
            });
        }

        if count > 0 {
            let percent = self.interp.intern("%")?;
            self.scope_mut().locals.push((percent, 0));
        }

        if rest {
            let name = self.interp.intern("%&")?;
            self.scope_mut().locals.push((name, count));

            self.bindings.push(Binding {
                slot: count,
                ty: None,
                destructure,
                span,
                name: Some(name),
                marks: Marks::default(),
            });
        }

        self.tasks.push(Task::LambdaBody {
            start,
            variadic: rest,
            span,
        });

        Ok(Mode::Form(call, true))
    }

    fn for_(&mut self, items: Items, span: Span) -> Result<Mode> {
        let known = self.known;

        if self.count(items) != 3 {
            return Err(fail(
                Fault::Form("for", "vector of clauses and one body"),
                span,
            ));
        }

        let Kind::Vector(clauses) = self.interp.forest.kind(self.item(items, 1)) else {
            return Err(fail(
                Fault::Form("for", "vector of clauses and one body"),
                span,
            ));
        };

        if !self.count(clauses).is_multiple_of(2) {
            return Err(fail(Fault::Form("for", "clauses in pairs"), span));
        }

        let leading = self
            .interp
            .forest
            .items(clauses)
            .first()
            .map(|&head| self.interp.forest.kind(head));

        if let Some(Kind::Keyword(key)) = leading
            && [known.let_, known.when, known.while_].contains(&key)
        {
            return Err(fail(Fault::Form("for", "a binding first"), span));
        }

        self.clause(For {
            items,
            clauses,
            at: 0,
            mark: self.scope().locals.len(),
            start: self.clauses.len(),
            span,
        })
    }

    fn clause(&mut self, mut frame: For) -> Result<Mode> {
        let known = self.known;

        if frame.at == self.count(frame.clauses) {
            self.tasks.push(Task::ForBody(frame));

            return Ok(Mode::Form(self.item(frame.items, 2), false));
        }

        let head = self.item(frame.clauses, frame.at);
        let form = self.item(frame.clauses, frame.at + 1);

        frame.at += 2;

        match self.interp.forest.kind(head) {
            Kind::Keyword(key) if key == known.let_ => {
                let Kind::Vector(vector) = self.interp.forest.kind(form) else {
                    return Err(fail(
                        Fault::Form(":let", "a vector of bindings"),
                        frame.span,
                    ));
                };

                if !self.count(vector).is_multiple_of(2) {
                    return Err(fail(Fault::Form(":let", "bindings in pairs"), frame.span));
                }

                self.pair(Pairs {
                    vector,
                    at: 0,
                    start: self.binds.len(),
                    then: Then::For(frame),
                })
            }
            Kind::Keyword(key) if key == known.when => {
                self.tasks.push(Task::When(frame));

                Ok(Mode::Form(form, false))
            }
            Kind::Keyword(key) if key == known.while_ => {
                self.tasks.push(Task::While(frame));

                Ok(Mode::Form(form, false))
            }
            _ => {
                self.tasks.push(Task::Each(frame, head));

                Ok(Mode::Form(form, false))
            }
        }
    }

    fn for_end(&mut self, frame: For, body: ExprId) -> Result<Mode> {
        self.scope_mut().locals.truncate(frame.mark);

        let clauses = self.interp.code.add_clauses(&self.clauses[frame.start..])?;

        self.clauses.truncate(frame.start);

        self.push(Node::For(clauses, body), frame.span)
            .map(Mode::Return)
    }

    fn body(&mut self, items: Items, from: usize, span: Span, tail: bool) -> Result<Mode> {
        match self.count(items).saturating_sub(from) {
            0 => self.push(Node::Const(Value::NIL), span).map(Mode::Return),
            1 => Ok(Mode::Form(self.item(items, from), tail)),
            _ => self.items(items, from, Build::Do(span, tail)),
        }
    }

    fn items(&mut self, items: Items, from: usize, build: Build) -> Result<Mode> {
        let start = self.ids.len();

        self.next_item(items, from, start, build)
    }

    fn next_item(&mut self, items: Items, at: usize, start: usize, build: Build) -> Result<Mode> {
        let count = self.count(items);

        if at == count {
            let node = self.build(build, start)?;

            self.ids.truncate(start);

            return Ok(Mode::Return(node));
        }

        let tail = matches!(build, Build::Do(_, true)) && at + 1 == count;

        self.tasks.push(Task::Items {
            items,
            at,
            start,
            build,
        });

        Ok(Mode::Form(self.item(items, at), tail))
    }

    fn build(&mut self, build: Build, start: usize) -> Result<ExprId> {
        match build {
            Build::Call(span) => self.call(start, span),
            Build::Collect(shape, span) => self.collection(shape, start, span),
            Build::Recur(span) => {
                let args = self.interp.code.add_exprs(&self.ids[start..])?;

                self.push(Node::Recur(args), span)
            }
            Build::Do(span, _) => {
                let ids = self.interp.code.add_exprs(&self.ids[start..])?;

                self.push(Node::Do(ids), span)
            }
        }
    }

    fn call(&mut self, start: usize, span: Span) -> Result<ExprId> {
        if let Some(folded) = self.fold(start, span)? {
            return Ok(folded);
        }

        let callee = self.ids[start];
        let args = self.interp.code.add_exprs(&self.ids[start + 1..])?;

        self.push(Node::Call(callee, args), span)
    }

    fn fold(&mut self, start: usize, span: Span) -> Result<Option<ExprId>> {
        let Some(function) = self.known_value(self.ids[start]) else {
            return Ok(None);
        };

        let mut values = Vec::with_capacity(self.ids.len() - start - 1);
        for &arg in &self.ids[start + 1..] {
            match self.known_value(arg) {
                Some(value) => values.push(value),
                None => return Ok(None),
            }
        }

        let (trace, detail) = (self.interp.trace.len(), self.interp.detail.len());

        match apply(self.interp, &function, &values, span) {
            Ok(value) => Ok(Some(self.push(Node::Const(value), span)?)),
            Err(error)
                if matches!(error.fault, Fault::Steps(_) | Fault::Cells(_) | Fault::Full) =>
            {
                Err(error)
            }
            Err(_) => {
                self.interp.trace.truncate(trace);
                self.interp.detail.truncate(detail);

                Ok(None)
            }
        }
    }

    /// Returns the value of a constant node or of a prelude var,
    /// which no program redefines, unless it is an impure builtin.
    fn known_value(&self, id: ExprId) -> Option<Value> {
        let value = match self.interp.code.node(id) {
            Node::Const(value) => value,
            Node::Global(var) => {
                let var = self.interp.var(*var);
                match var.ns == self.known.core {
                    true => var.value.as_ref()?,
                    false => return None,
                }
            }
            _ => return None,
        };

        match &value.0 {
            Repr::Fn(function) => match &**function {
                Function::Builtin(builtin) if !builtin.pure => None,
                _ => Some(value.clone()),
            },
            _ => Some(value.clone()),
        }
    }

    fn collection(&mut self, shape: Option<Shape>, start: usize, span: Span) -> Result<ExprId> {
        let slice = self.interp.code.add_exprs(&self.ids[start..])?;

        let node = match shape {
            Some(shape) => Node::Collect(shape, slice),
            None => Node::Entries(slice),
        };

        let node = self.push(node, span)?;

        self.fold_node(node, slice, span)
    }

    fn fold_node(&mut self, node: ExprId, items: Slice<ExprId>, span: Span) -> Result<ExprId> {
        let code = &self.interp.code;

        let constant_items = code
            .exprs(items)
            .iter()
            .all(|&id| matches!(code.node(id), Node::Const(_)));

        if !constant_items {
            return Ok(node);
        }

        match constant(self.interp, node) {
            Ok(value) => self.push(Node::Const(value), span),
            Err(error) => Err(error.at(span)),
        }
    }

    fn syntax_quote(&mut self, inner: Datum) -> Mode {
        let gensyms = self.gensyms.len();

        self.tasks.push(Task::Quote { gensyms });

        Mode::Template(inner, gensyms)
    }

    fn template(&mut self, datum: Datum, gensyms: usize) -> Result<Mode> {
        let span = self.interp.forest.span(datum);

        if self.marked(datum)? {
            return Err(fail(AnalysisFault::StrayUnsafe, span));
        }

        let (shape, items) = match self.interp.forest.kind(datum) {
            Kind::Symbol(sym) => {
                let mut value = data::value(self.interp, datum)?;
                let qualified = self.qualify(sym, gensyms)?;

                if let Repr::Symbol(symbol) = &mut value.0 {
                    symbol.name = qualified;
                }

                return self.push(Node::Const(value), span).map(Mode::Return);
            }
            Kind::Quoted(Quote::Unquote, inner) => return Ok(Mode::Form(inner, false)),
            Kind::Quoted(Quote::Splice, _) => {
                return Err(fail(Fault::Form("~@", "a collection around it"), span));
            }
            Kind::Quoted(Quote::Syntax, _) => return Err(fail(AnalysisFault::NestedQuote, span)),
            Kind::Quoted(Quote::Plain, inner) => {
                let quote = Value(Repr::Symbol(Symbol::plain(self.known.quote)));
                let head = self.push(Node::Const(quote), span)?;
                let start = self.ids.len();

                self.ids.push(head);
                self.tasks.push(Task::Quoted { start, span });

                return Ok(Mode::Template(inner, gensyms));
            }
            Kind::AnonFn(_) => {
                let form = data::value(self.interp, datum)?;
                let form = data::datum(self.interp, &form, span)?;

                return Ok(Mode::Template(form, gensyms));
            }
            Kind::Nil | Kind::Bool(_) | Kind::Int(_) | Kind::Str(_) | Kind::Keyword(_) => {
                return self.constant(datum, span);
            }
            Kind::List(items) => (Some(Shape::List), items),
            Kind::Vector(items) => (Some(Shape::Vector), items),
            Kind::Set(items) => (Some(Shape::Set), items),
            Kind::Map(items) => (None, items),
        };

        self.template_items(Templating {
            shape,
            items,
            at: 0,
            start: self.ids.len(),
            span,
            gensyms,
        })
    }

    fn template_items(&mut self, templating: Templating) -> Result<Mode> {
        let Templating {
            shape,
            items,
            at,
            start,
            span,
            gensyms,
        } = templating;

        if at == self.count(items) {
            let node = self.collection(shape, start, span)?;

            self.ids.truncate(start);

            return Ok(Mode::Return(node));
        }

        self.tasks.push(Task::Template(templating));

        let item = self.item(items, at);

        match (shape, self.interp.forest.kind(item)) {
            (Some(_), Kind::Quoted(Quote::Splice, inner)) => Ok(Mode::Form(inner, false)),
            _ => Ok(Mode::Template(item, gensyms)),
        }
    }

    fn template_item(&mut self, mut templating: Templating, id: ExprId) -> Result<Mode> {
        let item = self.item(templating.items, templating.at);

        let id = match (templating.shape, self.interp.forest.kind(item)) {
            (Some(_), Kind::Quoted(Quote::Splice, _)) => {
                self.push(Node::Splice(id), self.interp.forest.span(item))?
            }
            _ => id,
        };

        self.ids.push(id);
        templating.at += 1;

        self.template_items(templating)
    }

    fn qualify(&mut self, sym: Sym, gensyms: usize) -> Result<Sym> {
        let name = self.interp.forest.name(sym).to_owned();

        if let Some(base) = name.strip_suffix('#')
            && !base.is_empty()
            && !base.contains('/')
        {
            let made = self.gensyms[gensyms..]
                .iter()
                .find(|(from, _)| *from == sym);

            if let Some(&(_, generated)) = made {
                return Ok(generated);
            }

            self.interp.gensyms += 1;

            let generated = self
                .interp
                .intern(&format!("{base}__{}__auto__", self.interp.gensyms))?;

            self.gensyms.push((sym, generated));

            return Ok(generated);
        }

        let plain = name == "/" || name == "&" || name.starts_with('%');

        if plain || self.known.special(sym) {
            return Ok(sym);
        }

        if let Some((qualifier, local)) = name.split_once('/') {
            let qualifier = self.interp.intern(qualifier)?;

            let Some(target) = self.interp.alias(qualifier) else {
                return Ok(sym);
            };

            let target = self.interp.namespaces[target].name;
            let full = format!("{}/{local}", self.interp.forest.name(target));

            return self.interp.intern(&full);
        }

        let core = !self.interp.namespaces[self.interp.current]
            .vars
            .contains_key(&sym)
            && self.interp.namespaces[self.interp.core]
                .vars
                .contains_key(&sym);

        let ns = match core {
            true => self.known.core,
            false => self.interp.namespace_name(),
        };

        let qualified = format!("{}/{name}", self.interp.forest.name(ns));

        self.interp.intern(&qualified)
    }

    fn bind_pattern(&mut self, owner: Owner, pattern: Datum, fill: Fill) -> Result<Mode> {
        let base = self.pending.len();

        let need = match self.typed(pattern, fill)? {
            Some(need) => Some(need),
            None => self.walk(base)?,
        };

        Ok(self.walked(owner, base, need))
    }

    fn walked(&mut self, owner: Owner, base: usize, need: Option<(Datum, Wait)>) -> Mode {
        match need {
            Some((form, wait)) => {
                self.tasks.push(Task::Walk { owner, base, wait });

                Mode::Form(form, false)
            }
            None => Mode::Bound(owner),
        }
    }

    /// Binds the pending patterns above `base` until
    /// one needs the node of a form, which it returns.
    fn walk(&mut self, base: usize) -> Result<Option<(Datum, Wait)>> {
        while self.pending.len() > base
            && let Some(step) = self.pending.pop()
        {
            let need = match step {
                Pending::Bind {
                    pattern,
                    source,
                    span,
                } => self.source(pattern, source, span)?,
                Pending::Close {
                    binding,
                    start,
                    target,
                } => {
                    self.close(binding, start, target)?;

                    None
                }
            };

            if need.is_some() {
                return Ok(need);
            }
        }

        Ok(None)
    }

    /// Goes on with the pattern step `wait` once its form yields
    /// `id`, then binds the pending patterns above `base`.
    fn take(&mut self, wait: Wait, id: ExprId, base: usize) -> Result<Option<(Datum, Wait)>> {
        let need = match wait {
            Wait::Key {
                pattern,
                slot,
                default,
                span,
            } => self.keyed(pattern, slot, id, default, span)?,
            Wait::Default {
                pattern,
                slot,
                key,
                span,
            } => {
                let value = self.push(Node::Key(slot, key, Some(id)), span)?;

                self.typed(pattern, Fill::Node(value))?
            }
            Wait::Type { pattern, fill } => {
                self.bind(pattern, fill, Some(id))?;

                None
            }
        };

        match need {
            Some(need) => Ok(Some(need)),
            None => self.walk(base),
        }
    }

    fn source(
        &mut self,
        pattern: Datum,
        source: Source,
        span: Span,
    ) -> Result<Option<(Datum, Wait)>> {
        let node = match source {
            Source::Item(slot, index) => Node::Nth(slot, index),
            Source::Rest(slot, index) => Node::Rest(slot, index),
            Source::Whole(slot) => Node::Local(slot),
            Source::Key {
                slot,
                key: Key::Form(form),
                default,
            } => {
                let wait = Wait::Key {
                    pattern,
                    slot,
                    default,
                    span,
                };

                return Ok(Some((form, wait)));
            }
            Source::Key {
                slot,
                key: Key::Name(name),
                default,
            } => {
                let key = self.push(Node::Const(Value(Repr::Keyword(name))), span)?;

                return self.keyed(pattern, slot, key, default, span);
            }
        };

        let value = self.push(node, span)?;

        self.typed(pattern, Fill::Node(value))
    }

    fn keyed(
        &mut self,
        pattern: Datum,
        slot: u32,
        key: ExprId,
        default: Option<Datum>,
        span: Span,
    ) -> Result<Option<(Datum, Wait)>> {
        match default {
            Some(form) => {
                let wait = Wait::Default {
                    pattern,
                    slot,
                    key,
                    span,
                };

                Ok(Some((form, wait)))
            }
            None => {
                let value = self.push(Node::Key(slot, key, None), span)?;

                self.typed(pattern, Fill::Node(value))
            }
        }
    }

    fn typed(&mut self, pattern: Datum, fill: Fill) -> Result<Option<(Datum, Wait)>> {
        if self.marked(pattern)? {
            return Err(fail(
                AnalysisFault::StrayUnsafe,
                self.interp.forest.span(pattern),
            ));
        }

        match self.annotation(pattern)? {
            Some(form) => Ok(Some((form, Wait::Type { pattern, fill }))),
            None => self.bind(pattern, fill, None).map(|()| None),
        }
    }

    fn bind(&mut self, pattern: Datum, fill: Fill, ty: Option<ExprId>) -> Result<()> {
        let span = self.interp.forest.span(pattern);

        let name = match self.interp.forest.kind(pattern) {
            Kind::Symbol(_) => Some(self.local_name(pattern)?),
            _ => None,
        };

        let slot = match fill {
            Fill::Node(value) => {
                self.store(pattern, false)?;

                let slot = self.temp()?;

                self.binds.push(Bind {
                    slot,
                    value,
                    ty,
                    name,
                });

                slot
            }
            Fill::Param(slot, target) => {
                self.store(pattern, !matches!(target, Target::Each(_)))?;

                let slot = match slot {
                    Some(slot) => slot,
                    None => self.temp()?,
                };

                self.pending.push(Pending::Close {
                    binding: Binding {
                        slot,
                        ty,
                        destructure: Slice::EMPTY,
                        span,
                        name,
                        marks: self.marks(pattern)?,
                    },
                    start: self.binds.len(),
                    target,
                });

                slot
            }
        };

        match (self.interp.forest.kind(pattern), name) {
            (Kind::Symbol(_), Some(name)) => {
                self.scope_mut().locals.push((name, slot));

                Ok(())
            }
            (Kind::Vector(items), _) => self.vector_pattern(items, slot, span),
            (Kind::Map(items), _) => self.map_pattern(items, slot, span),
            _ => Err(fail(Fault::Form("binding", "symbol, vector or map"), span)),
        }
    }

    /// Records the `^{:store :views}` on `pattern`, refusing it
    /// on `let` binding, `for` clause and destructuring pattern,
    /// which no column holds whole and where `columned` is false.
    fn store(&mut self, pattern: Datum, columned: bool) -> Result<()> {
        let forest = &self.interp.forest;

        let mut pin = Override {
            binding: forest.span(pattern),
            at: forest.span(pattern),
            key: "",
            store: None,
            views: None,
        };

        for &form in forest.meta(pattern) {
            let Kind::Map(items) = forest.kind(form) else {
                continue;
            };

            for pair in forest.items(items).chunks(2) {
                let key = match self.keyword(pair[0]) {
                    Some("store") if pin.store.is_some() => {
                        let fault = Fault::Form(":store", "one value per binding");
                        return Err(fail(fault, forest.span(pair[0])));
                    }
                    Some("views") if pin.views.is_some() => {
                        let fault = Fault::Form(":views", "one value per binding");
                        return Err(fail(fault, forest.span(pair[0])));
                    }
                    Some("store") => {
                        pin.store = Some((self.storage(pair[1])?, forest.span(pair[0])));

                        ":store"
                    }
                    Some("views") => {
                        pin.views = Some((self.views(pair[1])?, forest.span(pair[0])));

                        ":views"
                    }
                    _ => continue,
                };

                if pin.key.is_empty() {
                    pin.key = key;
                    pin.at = forest.span(pair[0]);
                }
            }
        }

        if pin.key.is_empty() {
            return Ok(());
        }

        if !columned || !matches!(forest.kind(pattern), Kind::Symbol(_)) {
            let fault = Fault::Form(pin.key, PINNED);
            return Err(fail(fault, pin.at));
        }

        self.interp.overrides.push(pin);

        Ok(())
    }

    fn storage(&self, datum: Datum) -> Result<Storage> {
        let forest = &self.interp.forest;

        let name = match forest.kind(datum) {
            Kind::Symbol(sym) => forest.name(sym),
            _ => "",
        };

        match name {
            "b8" => Ok(Storage::B8),
            "b16" => Ok(Storage::B16),
            "b32" => Ok(Storage::B32),
            "b64" => Ok(Storage::B64),
            "b128" => Ok(Storage::B128),
            _ => Err(fail(
                Fault::Form(":store", "b8, b16, b32, b64 or b128"),
                forest.span(datum),
            )),
        }
    }

    fn views(&self, datum: Datum) -> Result<Need> {
        let forest = &self.interp.forest;
        let refused = || {
            fail(
                Fault::Form(":views", "set of `:bits` and `:word`"),
                forest.span(datum),
            )
        };

        let Kind::Set(items) = forest.kind(datum) else {
            return Err(refused());
        };

        let mut need = Need::default();
        for &item in forest.items(items) {
            match self.keyword(item) {
                Some("bits") => need.bits = true,
                Some("word") => need.word = true,
                _ => return Err(refused()),
            }
        }

        if need == Need::default() {
            return Err(refused());
        }

        Ok(need)
    }

    fn keyword(&self, datum: Datum) -> Option<&str> {
        match self.interp.forest.kind(datum) {
            Kind::Keyword(sym) => Some(self.interp.forest.name(sym)),
            _ => None,
        }
    }

    fn marks(&self, pattern: Datum) -> Result<Marks> {
        let known = self.known;

        let phases = [
            (known.static_, Marks::STATIC, ":static"),
            (known.secret, Marks::SECRET, ":secret"),
            (known.public, Marks::PUBLIC, ":public"),
        ];

        let mut marks = Marks::default();
        for &form in self.interp.forest.meta(pattern) {
            for (key, mark, label) in phases {
                if self.flag(form, key, label)? {
                    marks = marks.with(mark);
                }
            }
        }

        Ok(marks)
    }

    fn close(&mut self, binding: Binding, start: usize, target: Target) -> Result<()> {
        let destructure = self.interp.code.add_binds(&self.binds[start..])?;

        self.binds.truncate(start);

        let binding = Binding {
            destructure,
            ..binding
        };

        match target {
            Target::Bindings => self.bindings.push(binding),
            Target::Each(coll) => self.clauses.push(Clause::Each(coll, binding)),
        }

        Ok(())
    }

    fn vector_pattern(&mut self, items: Items, source: u32, span: Span) -> Result<()> {
        let known = self.known;
        let count = self.count(items);
        let mark = self.pending.len();

        let mut index = 0;
        let mut at = 0;
        let mut rested = false;

        while at < count {
            let item = self.item(items, at);
            let next = self.interp.forest.items(items).get(at + 1).copied();

            if rested && !self.is_keyword(item, known.as_) {
                return Err(fail(Fault::Form("&", "only `:as` after its binding"), span));
            }

            let (pattern, from) = if self.is_amp(item) {
                let rest = next.ok_or_else(|| fail(Fault::Form("&", "binding after it"), span))?;

                rested = true;
                at += 2;

                (rest, Source::Rest(source, index))
            } else if self.is_keyword(item, known.as_) {
                let name = next.ok_or_else(|| fail(Fault::Form(":as", "name after it"), span))?;

                at += 2;

                (name, Source::Whole(source))
            } else {
                let from = Source::Item(source, index);

                index += 1;
                at += 1;

                (item, from)
            };

            self.pending.push(Pending::Bind {
                pattern,
                source: from,
                span,
            });
        }

        self.pending[mark..].reverse();

        Ok(())
    }

    fn map_pattern(&mut self, items: Items, source: u32, span: Span) -> Result<()> {
        let known = self.known;
        let defaults = self.defaults(items)?;
        let mark = self.pending.len();

        for at in (0..self.count(items)).step_by(2) {
            let binding = self.item(items, at);
            let lookup = self.item(items, at + 1);

            match self.interp.forest.kind(binding) {
                Kind::Keyword(key) if key == known.or => {}
                Kind::Keyword(key) if key == known.as_ => {
                    self.pending.push(Pending::Bind {
                        pattern: lookup,
                        source: Source::Whole(source),
                        span,
                    });
                }
                Kind::Keyword(key) if key == known.keys => {
                    self.keys(lookup, source, defaults, span)?;
                }
                _ => {
                    let default = self.default(defaults, binding);

                    self.pending.push(Pending::Bind {
                        pattern: binding,
                        source: Source::Key {
                            slot: source,
                            key: Key::Form(lookup),
                            default,
                        },
                        span,
                    });
                }
            }
        }

        self.pending[mark..].reverse();

        Ok(())
    }

    fn keys(
        &mut self,
        names: Datum,
        source: u32,
        defaults: Option<Items>,
        span: Span,
    ) -> Result<()> {
        let Kind::Vector(names) = self.interp.forest.kind(names) else {
            return Err(fail(Fault::Form(":keys", "vector of names"), span));
        };

        for index in 0..self.count(names) {
            let name = self.item(names, index);
            let local = self.local_name(name)?;
            let default = self.default(defaults, name);

            self.pending.push(Pending::Bind {
                pattern: name,
                source: Source::Key {
                    slot: source,
                    key: Key::Name(local),
                    default,
                },
                span,
            });
        }

        Ok(())
    }

    fn defaults(&self, items: Items) -> Result<Option<Items>> {
        let or = self
            .interp
            .forest
            .items(items)
            .chunks(2)
            .find(|pair| self.is_keyword(pair[0], self.known.or));

        let Some(pair) = or else {
            return Ok(None);
        };

        match self.interp.forest.kind(pair[1]) {
            Kind::Map(defaults) => Ok(Some(defaults)),
            _ => Err(fail(
                Fault::Form(":or", "a map of defaults"),
                self.interp.forest.span(pair[1]),
            )),
        }
    }

    fn default(&self, defaults: Option<Items>, name: Datum) -> Option<Datum> {
        let Kind::Symbol(sym) = self.interp.forest.kind(name) else {
            return None;
        };

        self.interp
            .forest
            .items(defaults?)
            .chunks(2)
            .find(|pair| matches!(self.interp.forest.kind(pair[0]), Kind::Symbol(other) if other == sym))
            .map(|pair| pair[1])
    }

    fn annotation(&self, datum: Datum) -> Result<Option<Datum>> {
        let span = self.interp.forest.span(datum);

        let mut found = None;
        for &form in self.interp.forest.meta(datum) {
            if matches!(
                self.interp.forest.kind(form),
                Kind::Keyword(_) | Kind::Map(_)
            ) {
                continue;
            }

            if found.is_some() {
                return Err(fail(Fault::Form("binding", "one type annotation"), span));
            }

            found = Some(form);
        }

        Ok(found)
    }

    fn definition(
        &mut self,
        name: Datum,
        circuit: bool,
        span: Span,
    ) -> Result<(VarId, Value, Option<Datum>, bool)> {
        let Kind::Symbol(sym) = self.interp.forest.kind(name) else {
            return Err(fail(Fault::Form("def", "symbol to name"), span));
        };

        let (ns, local) = self.split(sym)?;

        if ns.is_some_and(|ns| ns != self.interp.namespace_name()) {
            return Err(fail(AnalysisFault::Qualified(sym), span));
        }

        let printable = self
            .interp
            .forest
            .name(local)
            .bytes()
            .all(|byte| byte.is_ascii_graphic());

        if !printable {
            return Err(fail(
                AnalysisFault::Ascii(local),
                self.interp.forest.span(name),
            ));
        }

        if self.marked(name)? {
            return Err(fail(
                AnalysisFault::StrayUnsafe,
                self.interp.forest.span(name),
            ));
        }

        let var = self.interp.define(self.interp.current, local)?;
        let ty = self.annotation(name)?;

        let count = self.interp.forest.meta(name).len();

        let mut meta = Vec::with_capacity(count);
        let mut private = false;
        let mut table = false;
        let mut mount = None;
        let mut protocol = None;
        let mut budget = None;

        for index in 0..count {
            let form = self.interp.forest.meta(name)[index];

            private |= self.flag(form, self.known.private, ":private")?;
            table |= self.flag(form, self.known.table, ":table")?;

            if self.flag(form, self.known.mount, ":mount")? {
                mount = Some(form);
            }

            self.protocol(form, &mut protocol)?;
            self.budget(form, var, &mut budget)?;
            meta.push(data::value(self.interp, form)?);
        }

        if let Some(form) = mount.filter(|_| table) {
            return Err(fail(
                Fault::Form(":mount", "definition without `^:table`"),
                self.interp.forest.span(form),
            ));
        }

        let tabled = table || mount.is_some();

        if let Some(key) = protocol.filter(|_| !tabled) {
            return Err(fail(
                Fault::Form(":protocol", "`^:table` or `^:mount` on its definition"),
                self.interp.forest.span(key),
            ));
        }

        if let Some(Budget { key, .. }) = budget.filter(|_| !tabled && !circuit) {
            return Err(fail(
                Fault::Form(
                    ":budget",
                    "`defcircuit`, `^:table` or `^:mount` on its definition",
                ),
                key,
            ));
        }

        self.interp.budgets.retain(|entry| entry.var != var);

        if let Some(budget) = budget {
            self.interp.budgets.push(budget);
        }

        self.interp.defined.retain(|&(known, _)| known != var);

        if tabled || circuit {
            let at = self.interp.forest.span(name);
            self.interp.defined.push((var, at));
        }

        Ok((var, Value::vector(meta)?, ty, private))
    }

    fn untyped(&self, form: &'static str, ty: Option<Datum>) -> Result<()> {
        match ty {
            Some(ty) => Err(fail(
                Fault::Form(form, "a name without a type"),
                self.interp.forest.span(ty),
            )),
            None => Ok(()),
        }
    }

    fn binding_vector(&self, items: Items, form: &'static str, span: Span) -> Result<Items> {
        let vector = self.item_or(items, 1)?;

        let Kind::Vector(bindings) = self.interp.forest.kind(vector) else {
            return Err(fail(Fault::Form(form, "vector of bindings"), span));
        };

        match self.count(bindings) % 2 {
            0 => Ok(bindings),
            _ => Err(fail(Fault::Form(form, "bindings in pairs"), span)),
        }
    }

    fn constant(&mut self, datum: Datum, span: Span) -> Result<Mode> {
        if !self.atom(datum) {
            self.stray(datum, false)?;
        }

        let value = data::value(self.interp, datum)?;

        self.push(Node::Const(value), span).map(Mode::Return)
    }

    fn local(&mut self, name: Sym) -> Result<Option<Node>> {
        let top = self.scopes.len() - 1;

        for depth in (0..=top).rev() {
            let origin = match self.scopes[depth].find(name) {
                Some(slot) => Capture::Local(slot),
                None if self.scopes[depth].this == Some(name) => Capture::This,
                None => continue,
            };

            if depth == top {
                return Ok(Some(match origin {
                    Capture::Local(slot) => Node::Local(slot),
                    Capture::Captured(index) => Node::Captured(index),
                    Capture::This => Node::This,
                }));
            }

            let mut index = 0;
            let mut source = origin;

            for scope in &mut self.scopes[depth + 1..=top] {
                index = scope.capture(source)?;
                source = Capture::Captured(index);
            }

            return Ok(Some(Node::Captured(index)));
        }

        Ok(None)
    }

    fn visible(&self, name: Sym) -> bool {
        self.scopes
            .iter()
            .any(|scope| scope.find(name).is_some() || scope.this == Some(name))
    }

    fn accessible(&self, id: VarId, span: Span) -> Result<VarId> {
        let var = self.interp.var(id);

        match var.private && var.ns != self.interp.namespace_name() {
            true => Err(fail(AnalysisFault::Private(var.ns, var.name), span)),
            false => Ok(id),
        }
    }

    fn unresolved(&self, sym: Sym, ns: Option<Sym>) -> Fault {
        match ns {
            Some(qualifier) if self.interp.scope(qualifier).is_none() => {
                match self.interp.namespace(qualifier) {
                    Some(_) => AnalysisFault::Unrequired(qualifier).into(),
                    None => Fault::UnknownNamespace(qualifier),
                }
            }
            _ => Fault::Unknown(sym),
        }
    }

    fn flag(&self, form: Datum, key: Sym, label: &'static str) -> Result<bool> {
        let items = match self.interp.forest.kind(form) {
            Kind::Keyword(sym) => return Ok(sym == key),
            Kind::Map(items) => self.interp.forest.items(items),
            _ => return Ok(false),
        };

        for pair in items.chunks(2) {
            if !self.is_keyword(pair[0], key) {
                continue;
            }

            return match self.interp.forest.kind(pair[1]) {
                Kind::Bool(on) => Ok(on),
                _ => Err(fail(
                    Fault::Form(label, "true or false"),
                    self.interp.forest.span(pair[1]),
                )),
            };
        }

        Ok(false)
    }

    fn marked(&self, datum: Datum) -> Result<bool> {
        for &form in self.interp.forest.meta(datum) {
            if self.flag(form, self.known.unsafe_, ":unsafe")? {
                return Ok(true);
            }
        }

        Ok(false)
    }

    fn head(&self, datum: Datum) -> Option<Sym> {
        let Kind::List(items) = self.interp.forest.kind(datum) else {
            return None;
        };

        let &first = self.interp.forest.items(items).first()?;

        match self.interp.forest.kind(first) {
            Kind::Symbol(sym) => Some(sym),
            _ => None,
        }
    }

    /// Refuses `:unsafe` anywhere in `datum`, its metadata
    /// included, but on a `hint` form outside metadata
    /// where `hints` holds, charging a step per datum.
    fn stray(&mut self, datum: Datum, hints: bool) -> Result<()> {
        let mut pending = vec![(datum, hints)];
        while let Some((datum, hints)) = pending.pop() {
            self.interp.charge(1)?;

            let hint = hints && self.head(datum) == Some(self.known.hint);

            if !hint && self.marked(datum)? {
                return Err(fail(
                    AnalysisFault::StrayUnsafe,
                    self.interp.forest.span(datum),
                ));
            }

            let forest = &self.interp.forest;
            pending.extend(forest.meta(datum).iter().map(|&form| (form, false)));

            match forest.kind(datum) {
                Kind::List(items)
                | Kind::Vector(items)
                | Kind::Map(items)
                | Kind::Set(items)
                | Kind::AnonFn(items) => {
                    pending.extend(forest.items(items).iter().map(|&item| (item, hints)));
                }
                Kind::Quoted(_, inner) => pending.push((inner, hints)),
                Kind::Nil
                | Kind::Bool(_)
                | Kind::Int(_)
                | Kind::Str(_)
                | Kind::Symbol(_)
                | Kind::Keyword(_) => {}
            }
        }

        Ok(())
    }

    fn unroll(&self, vector: Datum) -> Result<u32> {
        let mut count = None;
        for &form in self.interp.forest.meta(vector) {
            let Kind::Map(items) = self.interp.forest.kind(form) else {
                continue;
            };

            for pair in self.interp.forest.items(items).chunks(2) {
                if !self.is_keyword(pair[0], self.known.unroll) {
                    continue;
                }

                if count.is_some() {
                    return Err(fail(
                        Fault::Form(":unroll", "one value per loop"),
                        self.interp.forest.span(pair[0]),
                    ));
                }

                let bounded = match self.interp.forest.kind(pair[1]) {
                    Kind::Int(int) if !int.negative() => u32::try_from(int.magnitude())
                        .ok()
                        .filter(|count| (1..=MAX_ROWS).contains(count)),
                    _ => None,
                };

                let Some(bounded) = bounded else {
                    return Err(fail(
                        Fault::Form(":unroll", "count of iterations from 1 to 2^31"),
                        self.interp.forest.span(pair[1]),
                    ));
                };

                count = Some(bounded);
            }
        }

        Ok(count.unwrap_or(1))
    }

    fn protocol(&self, form: Datum, seen: &mut Option<Datum>) -> Result<()> {
        let Kind::Map(items) = self.interp.forest.kind(form) else {
            return Ok(());
        };

        for pair in self.interp.forest.items(items).chunks(2) {
            if !self.is_keyword(pair[0], self.known.protocol) {
                continue;
            }

            if seen.replace(pair[0]).is_some() {
                return Err(fail(
                    Fault::Form(":protocol", "one value per definition"),
                    self.interp.forest.span(pair[0]),
                ));
            }

            let named = self.is_keyword(pair[1], self.known.args)
                || self.is_keyword(pair[1], self.known.pair);

            if !named {
                return Err(fail(
                    Fault::Form(":protocol", "`:args` or `:pair`"),
                    self.interp.forest.span(pair[1]),
                ));
            }
        }

        Ok(())
    }

    fn budget(&self, form: Datum, var: VarId, seen: &mut Option<Budget>) -> Result<()> {
        let forest = &self.interp.forest;

        let items = match forest.kind(form) {
            Kind::Map(items) => items,
            Kind::Keyword(sym) if forest.name(sym) == "budget" => {
                return Err(fail(Fault::Form(":budget", BUDGET_FORM), forest.span(form)));
            }
            _ => return Ok(()),
        };

        for pair in forest.items(items).chunks(2) {
            if !matches!(forest.kind(pair[0]), Kind::Keyword(sym) if forest.name(sym) == "budget") {
                continue;
            }

            if seen.is_some() {
                return Err(fail(
                    Fault::Form(":budget", "one value per definition"),
                    forest.span(pair[0]),
                ));
            }

            let (bytes, terms) = self.limits(pair[1])?;

            *seen = Some(Budget {
                var,
                bytes,
                terms,
                key: forest.span(pair[0]),
            });
        }

        Ok(())
    }

    fn limits(&self, datum: Datum) -> Result<(Option<u32>, Option<u32>)> {
        let forest = &self.interp.forest;

        let refused = |at| fail(Fault::Form(":budget", BUDGET_FORM), forest.span(at));

        let Kind::Map(items) = forest.kind(datum) else {
            return Err(refused(datum));
        };

        let (mut bytes, mut terms) = (None, None);
        for pair in forest.items(items).chunks(2) {
            let slot = match forest.kind(pair[0]) {
                Kind::Keyword(sym) if forest.name(sym) == "bytes-per-row" => &mut bytes,
                Kind::Keyword(sym) if forest.name(sym) == "terms-per-cell" => &mut terms,
                _ => return Err(refused(pair[0])),
            };

            let count = match forest.kind(pair[1]) {
                Kind::Int(int) if !int.negative() => u32::try_from(int.magnitude()).ok(),
                _ => None,
            };

            *slot = Some(
                count
                    .filter(|&count| count > 0)
                    .ok_or_else(|| refused(pair[1]))?,
            );
        }

        match (bytes, terms) {
            (None, None) => Err(refused(datum)),
            limits => Ok(limits),
        }
    }

    fn split(&mut self, sym: Sym) -> Result<(Option<Sym>, Sym)> {
        self.scratch.clear();
        self.scratch.push_str(self.interp.forest.name(sym));

        match self.scratch.split_once('/') {
            Some((ns, local)) if !ns.is_empty() && !local.is_empty() => {
                let at = ns.len();
                let ns = self.interp.intern(&self.scratch[..at])?;
                let local = self.interp.intern(&self.scratch[at + 1..])?;

                Ok((Some(ns), local))
            }
            _ => Ok((None, sym)),
        }
    }

    fn local_name(&mut self, datum: Datum) -> Result<Sym> {
        let span = self.interp.forest.span(datum);
        match self.interp.forest.kind(datum) {
            Kind::Symbol(_) if self.is_amp(datum) => {
                Err(fail(Fault::Form("&", "a binding after it"), span))
            }
            Kind::Symbol(sym) => match self.split(sym)? {
                (None, name) => Ok(name),
                (Some(_), _) => Err(fail(AnalysisFault::Qualified(sym), span)),
            },
            _ => Err(fail(Fault::Form("a binding", "a symbol"), span)),
        }
    }

    fn is_amp(&self, datum: Datum) -> bool {
        matches!(self.interp.forest.kind(datum), Kind::Symbol(sym) if sym == self.known.amp)
    }

    fn is_keyword(&self, datum: Datum, name: Sym) -> bool {
        matches!(self.interp.forest.kind(datum), Kind::Keyword(sym) if sym == name)
    }

    fn atom(&self, datum: Datum) -> bool {
        matches!(
            self.interp.forest.kind(datum),
            Kind::Symbol(_)
                | Kind::Nil
                | Kind::Bool(_)
                | Kind::Int(_)
                | Kind::Str(_)
                | Kind::Keyword(_)
        )
    }

    fn temp(&mut self) -> Result<u32> {
        let scope = self.scope_mut();
        let slot = scope.slots;

        scope.slots = slot.checked_add(1).ok_or(Fault::Full)?;

        Ok(slot)
    }

    fn scope(&self) -> &Scope {
        &self.scopes[self.scopes.len() - 1]
    }

    fn scope_mut(&mut self) -> &mut Scope {
        let top = self.scopes.len() - 1;

        &mut self.scopes[top]
    }

    fn count(&self, items: Items) -> usize {
        self.interp.forest.items(items).len()
    }

    fn item(&self, items: Items, index: usize) -> Datum {
        self.interp.forest.items(items)[index]
    }

    fn item_or(&self, items: Items, index: usize) -> Result<Datum> {
        self.interp
            .forest
            .items(items)
            .get(index)
            .copied()
            .ok_or_else(|| Fault::Form("a form", "more items").into())
    }

    fn push(&mut self, node: Node, span: Span) -> Result<ExprId> {
        self.interp.code.push(node, span)
    }
}

/// Analyzes one top-level form into a lambda of
/// no parameters, which the machine runs at once.
pub(crate) fn analyze_top(interp: &mut Interpreter, datum: Datum) -> Result<LambdaId> {
    let span = interp.forest.span(datum);

    let mut analyzer = Analyzer::new(interp);
    let body = analyzer.run(datum)?;
    let scope = analyzer.scopes.pop().ok_or(Fault::Full)?;

    let lambda = Lambda {
        params: analyzer.interp.code.add_bindings(&[])?,
        variadic: false,
        slots: scope.slots,
        captures: analyzer.interp.code.add_captures(&[])?,
        body,
        span,
    };

    analyzer.interp.code.add_lambda(lambda)
}

/// Returns the macro var `datum` calls, its head
/// resolved as a top-level form resolves it.
pub(crate) fn macro_head(interp: &mut Interpreter, datum: Datum) -> Result<Option<VarId>> {
    Analyzer::new(interp).macro_var(datum)
}

/// Refuses `:unsafe` anywhere in a form as read or
/// expanded but on a `hint` form outside metadata.
pub(crate) fn marks(interp: &mut Interpreter, datum: Datum) -> Result<()> {
    Analyzer::new(interp).stray(datum, true)
}

fn fail(fault: impl Into<Error>, span: Span) -> Error {
    let error: Error = fault.into();

    error.at(span)
}
