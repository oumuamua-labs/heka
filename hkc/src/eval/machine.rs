// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use core::mem;
use std::rc::Rc;

use crate::source::Span;
use crate::syntax::forest::{Datum, Items, Kind, Sym};

use super::analyze::{analyze_top, macro_head, marks};
use super::builtins::{Builtin, Driver, Expand, Op, Source, Step, bit, index, lookup, seq_items};
use super::check::{self, Call, Called, Checked, Entry, Finish, Recur};
use super::data;
use super::expr::{
    Bind, Binding, Capture, Clause, DefKind, ExprId, Lambda, LambdaId, Marks, Node, Shape, Slice,
};
use super::fault::{Error, Fault, Result, Tag};
use super::layout::{PINNED, WITNESS};
use super::native;
use super::term::{SeedKind, Term};
use super::types::{Family, Type, coerce, struct_type};
use super::value::{Closure, Function, Map, Repr, Set, Truth, Value, depth_over, key_eq};
use super::{Interpreter, VarId};

const TRACE: usize = 8;

enum Mode {
    /// A node to evaluate in the running frame.
    Eval(ExprId),

    /// A value for the continuation on top.
    Return(Value),
}

/// The machine state a run found on entry,
/// which the run leaves behind when it ends.
#[derive(Clone, Copy)]
struct Floor {
    conts: usize,
    frames: usize,
    stack: usize,
}

/// A running closure: where its slots start,
/// the function itself, and the call that entered it.
pub(crate) struct Frame {
    pub(crate) call: Option<Span>,

    base: usize,
    function: Rc<Function>,
}

#[derive(Clone, Copy)]
enum Wait {
    /// The collection of the binding clause at this index.
    Items(u32, Binding),

    /// The binding of the clause at this index, filled.
    Bound(u32),

    /// The binds of the `:let` clause at this index.
    Let(u32),

    /// The test of the `:when` clause at this index.
    When(u32),

    /// The test of the `:while` clause at this index.
    While(u32),

    /// The body.
    Body,
}

struct Cursor {
    clause: u32,
    binding: Binding,
    items: Source,
    at: usize,
}

pub(crate) struct Iteration {
    clauses: Slice<Clause>,
    body: ExprId,
    loops: Vec<Cursor>,
    out: Vec<Value>,
    wait: Wait,
    span: Span,
}

/// A collection literal while its items run.
pub(crate) struct Collecting {
    shape: Option<Shape>,
    items: Slice<ExprId>,
    next: u32,
    values: Vec<Value>,
    splice: bool,
    span: Span,
}

/// What is left to do once the step in progress yields a value.
pub(crate) enum Cont {
    /// An `if` waiting for the test that picks its branch.
    If {
        then: ExprId,
        otherwise: ExprId,
        span: Span,
    },

    /// A selecting `if` waiting for its `then` arm, its other arm next.
    Otherwise {
        test: Term,
        otherwise: ExprId,
        span: Span,
    },

    /// A selecting `if` waiting for its other arm, with
    /// the value and the table calls of its `then` arm.
    Merge {
        test: Term,
        then: Value,
        calls: Vec<Call>,
        span: Span,
    },

    /// The forms of a `do` from `next`.
    Do { ids: Slice<ExprId>, next: u32 },

    /// Binds from `next`, then the body if there is one.
    Binds {
        binds: Slice<Bind>,
        next: u32,
        then: Option<ExprId>,
    },

    /// A bind waiting for its value.
    Assign { bind: Bind },

    /// A binding waiting for its value.
    Fill { binding: Binding },

    /// A `value` waiting for its type, then stored and destructured.
    Coerce {
        slot: u32,
        span: Span,
        value: Value,
        destructure: Slice<Bind>,
        secret: bool,
    },

    /// The parameters of a call from `next`, then the body.
    Params {
        params: Slice<Binding>,
        next: u32,
        body: ExprId,
    },

    /// The initial values of a loop from `next`, then its
    /// body and the count of copies `:unroll` runs each pass on.
    Inits {
        inits: Slice<ExprId>,
        bindings: Slice<Binding>,
        next: u32,
        body: (ExprId, u32),
        span: Span,
    },

    /// The body of a loop, where its `recur` comes back.
    Loop {
        bindings: Slice<Binding>,
        body: ExprId,
    },

    /// The body of a loop under a check, where its `recur`
    /// comes back, by the index of the loop in the check.
    Table {
        index: usize,
        bindings: Slice<Binding>,
        body: ExprId,
    },

    /// A copy of an unrolled loop's body past the first, by
    /// the loop's index, whose value ends the arm that ran it
    /// once the stack from `from` holds that arm's locals again.
    Copy {
        index: usize,
        from: usize,
        saved: Vec<Value>,
    },

    /// The body of a closure, where its `recur` comes
    /// back and whose value pops the closure's frame.
    Body {
        params: Slice<Binding>,
        body: ExprId,
    },

    /// The body of a table function run as its own table, with
    /// the caller's arguments and floor of conditions to take back.
    Tabled {
        table: usize,
        args: Vec<Value>,
        floor: usize,
        span: Span,
    },

    /// The values of a `recur` from `next`.
    Recur {
        args: Slice<ExprId>,
        next: u32,
        span: Span,
    },

    /// The bindings of a `recur` from `next`,
    /// its values on the stack from `top`.
    Rebind {
        bindings: Slice<Binding>,
        next: u32,
        top: usize,
        body: ExprId,
    },

    /// A call waiting for its callee, then its arguments.
    Callee { args: Slice<ExprId>, span: Span },

    /// The arguments of a call from `next`,
    /// pushed on the stack from `start`.
    Args {
        f: Value,
        args: Slice<ExprId>,
        next: u32,
        start: usize,
        span: Span,
    },

    /// The items of a collection literal.
    Collect(Collecting),

    /// A `for` in progress.
    For(Iteration),

    /// A key to look up in a destructured map.
    Key { slot: u32, default: Option<ExprId> },

    /// A var to define with the value.
    Def { index: u32, span: Span },

    /// The value of a `def` waiting for its type, then the var it defines.
    DefType {
        index: u32,
        value: Value,
        span: Span,
    },

    /// A struct type to define by its field map.
    Struct { index: u32, span: Span },

    /// A builtin that calls functions, waiting to resume.
    Drive { driver: Driver, span: Span },

    /// A composition whose functions before `next` are still to call.
    Compose {
        comp: Rc<Function>,
        next: usize,
        span: Span,
    },

    /// The struct type of a family, waiting for its field map.
    Instantiate {
        family: Rc<Family>,
        args: Vec<Value>,
        span: Span,
    },
}

/// What expands a macro: a Rust rewrite of its
/// call form, or a Heka function of its arguments.
pub(crate) enum Expander {
    /// A core macro.
    Rust(Expand),

    /// A `defmacro`.
    Heka(Value),
}

/// Evaluates one top-level form: a macro call once
/// expanded, a `do` form by form, anything else at once.
pub(crate) fn top(interp: &mut Interpreter, datum: Datum) -> Result<Value> {
    let mut forms = vec![datum];
    let mut last = Value::NIL;

    while let Some(datum) = forms.pop() {
        let datum = expand_top(interp, datum)?;

        if let Some(items) = headed(interp, datum, interp.known.do_) {
            last = Value::NIL;
            forms.extend(interp.forest.items(items)[1..].iter().rev());

            continue;
        }

        last = run_top(interp, datum)?;
    }

    Ok(last)
}

/// Runs the circuit `name` with its static parameters bound to
/// `statics` and the others to `inputs`, each in declaration order.
pub(crate) fn run(
    interp: &mut Interpreter,
    name: &str,
    statics: &[Value],
    inputs: &[Value],
) -> Result<Value> {
    let (_, function, lambda) = circuit_named(interp, name)?;
    let arguments = circuit_arguments(interp, lambda, statics, inputs)?;

    launch(interp, function, &arguments, lambda.span)
}

/// Checks the circuit `name` with its static parameters bound
/// to `statics` in order, its secret and public ones to terms.
pub(crate) fn check(interp: &mut Interpreter, name: &str, statics: &[Value]) -> Result<Checked> {
    let (var, function, lambda) = circuit_named(interp, name)?;

    check::start(interp, var);

    let checked = parameters(interp, lambda, statics)
        .and_then(|inputs| launch(interp, function, &inputs, lambda.span))
        .and_then(|_| check::conclude(interp));

    interp.check = None;

    checked
}

/// Calls the function value `f` on `args`.
pub(crate) fn apply(
    interp: &mut Interpreter,
    f: &Value,
    args: &[Value],
    span: Span,
) -> Result<Value> {
    let floor = floor(interp);
    let start = interp.stack.len();

    interp.stack.extend(args.iter().cloned());

    let mode = call(interp, f, start, span);

    execute(interp, mode, floor, span)
}

/// Returns what expands the macro the var `var` holds.
pub(crate) fn expander(interp: &Interpreter, var: VarId, span: Span) -> Result<Expander> {
    let found = interp.var(var);
    let value = found
        .value
        .clone()
        .ok_or(Fault::Unbound(found.ns, found.name))?;

    let Repr::Fn(function) = &value.0 else {
        return Err(Error::from(Fault::NotCallable(Tag::of(&value))).at(span));
    };

    match &**function {
        Function::Builtin(Builtin {
            op: Op::Macro(expand),
            ..
        }) => Ok(Expander::Rust(*expand)),
        Function::Closure(_) => Ok(Expander::Heka(value.clone())),
        _ => Err(Error::from(Fault::NotCallable(Tag::Fn)).at(span)),
    }
}

/// Expands the macro call `datum` once,
/// into a datum of the interpreter's forest.
pub(crate) fn expand_macro(
    interp: &mut Interpreter,
    var: VarId,
    datum: Datum,
    span: Span,
) -> Result<Datum> {
    let expansion = match expander(interp, var, span)? {
        Expander::Rust(expand) => rewrite(interp, expand, datum, span)?,
        Expander::Heka(f) => {
            let args = data::arguments(interp, datum, span)?;
            let expansion = apply(interp, &f, &args, span)?;

            data::datum(interp, &expansion, span)?
        }
    };

    marks(interp, expansion)?;

    Ok(expansion)
}

/// Rewrites the call form `datum` with the core macro `expand`,
/// charging every datum and item slot it adds to the forest.
pub(crate) fn rewrite(
    interp: &mut Interpreter,
    expand: Expand,
    datum: Datum,
    span: Span,
) -> Result<Datum> {
    let before = interp.forest.size() + interp.forest.slots();
    let datum = expand(interp, datum, span).map_err(|error| error.at(span))?;
    let added = (interp.forest.size() + interp.forest.slots() - before) as u64;

    interp.charge(added)?;
    interp.meter.grow(added)?;

    Ok(datum)
}

/// Builds the collection a `Collect` or
/// `Entries` node of constant items stands for.
pub(crate) fn constant(interp: &mut Interpreter, node: ExprId) -> Result<Value> {
    let span = interp.code.span(node);

    let (shape, items) = match interp.code.node(node) {
        Node::Collect(shape, items) => (Some(*shape), *items),
        Node::Entries(items) => (None, *items),
        _ => return Err(Error::from(Fault::Form("a constant", "a collection")).at(span)),
    };

    let mut values = Vec::with_capacity(items.len());
    for &id in interp.code.exprs(items) {
        match interp.code.node(id) {
            Node::Const(value) => values.push(value.clone()),
            _ => return Err(Error::from(Fault::Form("a constant", "constant items")).at(span)),
        }
    }

    match shape {
        Some(shape) => collection(interp, shape, values),
        None => map(interp, values),
    }
    .map_err(|error| error.at(span))
}

fn circuit_named(interp: &mut Interpreter, name: &str) -> Result<(VarId, Rc<Function>, Lambda)> {
    let (ns, local) = match name.split_once('/') {
        Some((ns, local)) if !ns.is_empty() && !local.is_empty() => {
            (Some(interp.intern(ns)?), interp.intern(local)?)
        }
        _ => (None, interp.intern(name)?),
    };

    let var = match ns {
        Some(ns) => interp
            .namespace(ns)
            .filter(|&index| interp.namespaces[index].loaded)
            .and_then(|index| interp.namespaces[index].vars.get(&local).copied()),
        None => interp.lookup(None, local),
    };

    let var = var.ok_or(Fault::Unknown(local))?;
    let value = interp
        .var(var)
        .value
        .clone()
        .ok_or(Fault::NotACircuit(local))?;

    let Repr::Fn(function) = &value.0 else {
        return Err(Fault::NotACircuit(local).into());
    };

    let Function::Circuit(closure) = &**function else {
        return Err(Fault::NotACircuit(local).into());
    };

    let lambda = interp.code.lambda(closure.lambda);

    interp.current = interp.namespace(interp.var(var).ns).unwrap_or(interp.user);

    Ok((var, function.clone(), lambda))
}

fn parameters(interp: &mut Interpreter, lambda: Lambda, statics: &[Value]) -> Result<Vec<Value>> {
    let count = lambda.params.len();

    for at in 0..count {
        let binding = interp.code.bindings(lambda.params)[at];

        match (binding.marks, binding.ty) {
            (Marks::STATIC, _) | (Marks::SECRET | Marks::PUBLIC, Some(_)) => {}
            (Marks::SECRET | Marks::PUBLIC, None) => {
                let name = parameter(interp, binding)?;
                return Err(Error::from(Fault::Untyped(name)).at(binding.span));
            }
            _ => {
                let name = parameter(interp, binding)?;
                return Err(Error::from(Fault::Phaseless(name)).at(binding.span));
            }
        }
    }

    let mut placeholders = Vec::with_capacity(count);
    for at in 0..count {
        let binding = interp.code.bindings(lambda.params)[at];

        let kind = match binding.marks {
            Marks::SECRET => SeedKind::Secret,
            Marks::PUBLIC => SeedKind::Public,
            _ => continue,
        };

        let name = parameter(interp, binding)?;

        placeholders.push(check::placeholder(interp, kind, name, binding.span)?);
    }

    circuit_arguments(interp, lambda, statics, &placeholders)
}

fn circuit_arguments(
    interp: &Interpreter,
    lambda: Lambda,
    statics: &[Value],
    inputs: &[Value],
) -> Result<Vec<Value>> {
    let bindings = interp.code.bindings(lambda.params);
    let wanted = bindings
        .iter()
        .filter(|binding| binding.marks == Marks::STATIC)
        .count();

    if wanted != statics.len() {
        let fault = Fault::Statics {
            expected: wanted as u64,
            got: statics.len() as u64,
        };

        return Err(Error::from(fault).at(lambda.span));
    }

    let others = (bindings.len() - wanted) as u32;

    if others as usize != inputs.len() {
        let fault = Fault::Arity {
            min: others,
            max: Some(others),
            got: inputs.len() as u32,
        };

        return Err(Error::from(fault).at(lambda.span));
    }

    let (mut statics, mut inputs) = (statics.iter(), inputs.iter());

    Ok(bindings
        .iter()
        .filter_map(|binding| match binding.marks {
            Marks::STATIC => statics.next(),
            _ => inputs.next(),
        })
        .cloned()
        .collect())
}

fn parameter(interp: &mut Interpreter, binding: Binding) -> Result<Sym> {
    match binding.name {
        Some(name) => Ok(name),
        None => interp.intern("_"),
    }
}

fn launch(
    interp: &mut Interpreter,
    function: Rc<Function>,
    inputs: &[Value],
    span: Span,
) -> Result<Value> {
    let floor = floor(interp);
    let start = interp.stack.len();

    interp.stack.extend(inputs.iter().cloned());

    let mode = invoke(interp, function, start, span, None);

    execute(interp, mode, floor, span)
}

fn execute(
    interp: &mut Interpreter,
    mut mode: Result<Mode>,
    floor: Floor,
    mut at: Span,
) -> Result<Value> {
    loop {
        mode = match mode {
            Ok(Mode::Eval(id)) => {
                at = interp.code.span(id);

                eval(interp, id).map_err(|error| error.at(at))
            }
            Ok(Mode::Return(value)) => {
                if interp.conts.len() > floor.conts
                    && let Some(cont) = interp.conts.pop()
                {
                    resume(interp, cont, value)
                } else {
                    return Ok(value);
                }
            }
            Err(error) => return Err(unwind(interp, error.at(at), floor)),
        };
    }
}

fn unwind(interp: &mut Interpreter, error: Error, floor: Floor) -> Error {
    let room = TRACE.saturating_sub(interp.trace.len());

    let calls = interp.frames[floor.frames..]
        .iter()
        .rev()
        .filter_map(|frame| frame.call)
        .take(room);

    interp.trace.extend(calls);

    interp.conts.truncate(floor.conts);
    interp.frames.truncate(floor.frames);
    interp.stack.truncate(floor.stack);

    error
}

fn eval(interp: &mut Interpreter, id: ExprId) -> Result<Mode> {
    interp.charge(1)?;

    let span = interp.code.span(id);
    let node = interp.code.node(id).clone();

    match node {
        Node::Const(value) => Ok(Mode::Return(value)),
        Node::Local(slot) => Ok(Mode::Return(local(interp, slot))),
        Node::Captured(index) => Ok(Mode::Return(captured(interp, index))),
        Node::This => Ok(Mode::Return(this(interp))),
        Node::Global(var) => global(interp, var).map(Mode::Return),
        Node::Nth(slot, index) => nth(interp, slot, index).map(Mode::Return),
        Node::Rest(slot, index) => rest(interp, slot, index).map(Mode::Return),
        Node::If(test, then, otherwise) => match leaf(interp, test)? {
            Some(value) => branch(interp, &value, then, otherwise, span),
            None => {
                push(
                    interp,
                    Cont::If {
                        then,
                        otherwise,
                        span,
                    },
                )?;

                Ok(Mode::Eval(test))
            }
        },
        Node::Do(ids) => sequence(interp, ids, 0),
        Node::Let(binds, body) => bind_all(interp, binds, 0, Some(body)),
        Node::Loop(inits, bindings, body, unroll) => {
            loop_inits(interp, inits, bindings, 0, (body, unroll), span)
        }
        Node::Recur(args) => recur(interp, args, 0, span),
        Node::Fn(lambda) => closure(interp, lambda).map(Mode::Return),
        Node::Call(callee, args) => match leaf(interp, callee)? {
            Some(f) => {
                let start = interp.stack.len();

                arguments(interp, f, args, 0, start, span)
            }
            None => {
                push(interp, Cont::Callee { args, span })?;

                Ok(Mode::Eval(callee))
            }
        },
        Node::Collect(shape, items) => collect(
            interp,
            Collecting {
                shape: Some(shape),
                items,
                next: 0,
                values: Vec::with_capacity(items.len()),
                splice: false,
                span,
            },
        ),
        Node::Entries(items) => collect(
            interp,
            Collecting {
                shape: None,
                items,
                next: 0,
                values: Vec::with_capacity(items.len()),
                splice: false,
                span,
            },
        ),
        Node::Splice(_) => Err(Fault::Unquote.into()),
        Node::For(clauses, body) => clause(
            interp,
            Iteration {
                clauses,
                body,
                loops: Vec::new(),
                out: Vec::new(),
                wait: Wait::Body,
                span,
            },
            0,
        ),
        Node::Def(index) => match interp.code.def(index).value {
            Some(value) => {
                push(interp, Cont::Def { index, span })?;

                Ok(Mode::Eval(value))
            }
            None => define(interp, index, None),
        },
        Node::Struct(index) => {
            let fields = interp.code.structure(index).fields;

            push(interp, Cont::Struct { index, span })?;

            Ok(Mode::Eval(fields))
        }
        Node::Key(slot, key, default) => match leaf(interp, key)? {
            Some(key) => keyed(interp, slot, &key, default),
            None => {
                push(interp, Cont::Key { slot, default })?;

                Ok(Mode::Eval(key))
            }
        },
    }
}

fn resume(interp: &mut Interpreter, cont: Cont, value: Value) -> Result<Mode> {
    match cont {
        Cont::If {
            then,
            otherwise,
            span,
        } => branch(interp, &value, then, otherwise, span),
        Cont::Otherwise {
            test,
            otherwise,
            span,
        } => {
            let calls = check::leave_arm(interp);

            check::enter_arm(interp, test, false);

            push(
                interp,
                Cont::Merge {
                    test,
                    then: value,
                    calls,
                    span,
                },
            )?;

            Ok(Mode::Eval(otherwise))
        }
        Cont::Merge {
            test,
            then,
            calls,
            span,
        } => {
            let otherwise = check::leave_arm(interp);

            check::guarded(interp, test, &calls, &otherwise, span)?;

            check::select(interp, test, then, value, span)
                .map(Mode::Return)
                .map_err(|error| error.at(span))
        }
        Cont::Do { ids, next } => sequence(interp, ids, next),
        Cont::Binds { binds, next, then } => bind_all(interp, binds, next, then),
        Cont::Assign { bind } => {
            let span = interp.code.span(bind.value);

            check::named(interp, &value, bind.name)?;

            typed(interp, bind.slot, bind.ty, span, value, Slice::EMPTY, false)
        }
        Cont::Fill { binding } => fill(interp, binding, value),
        Cont::Coerce {
            slot,
            span,
            value: held,
            destructure,
            secret,
        } => {
            let coerced =
                coerce(interp, &value, held).map_err(|error| error.withheld(secret).at(span))?;

            settle(interp, slot, coerced, destructure)
        }
        Cont::Params { params, next, body } => fill_params(interp, params, next, body),
        Cont::Inits {
            inits,
            bindings,
            next,
            body,
            span,
        } => loop_inits(interp, inits, bindings, next, body, span),
        Cont::Loop { .. } => Ok(Mode::Return(value)),
        Cont::Table {
            index,
            bindings,
            body,
        } => match check::finish(interp, index, value)? {
            Finish::Again(states) => {
                push(
                    interp,
                    Cont::Table {
                        index,
                        bindings,
                        body,
                    },
                )?;

                passing(interp, bindings, body, states)
            }
            Finish::Done(value) => Ok(Mode::Return(value)),
        },
        Cont::Copy { index, from, saved } => {
            interp.stack.truncate(from);
            interp.stack.extend(saved);

            check::copied(interp, index).map(|()| Mode::Return(value))
        }
        Cont::Body { .. } => {
            if let Some(frame) = interp.frames.pop() {
                interp.stack.truncate(frame.base);
            }

            Ok(Mode::Return(value))
        }
        Cont::Tabled {
            table,
            args,
            floor,
            span,
        } => {
            let results = check::tabled(interp, table, value, &args, floor, span);

            give(interp, args);

            results.map(Mode::Return).map_err(|error| error.at(span))
        }
        Cont::Recur { args, next, span } => {
            interp.stack.push(value);

            recur(interp, args, next, span)
        }
        Cont::Rebind {
            bindings,
            next,
            top,
            body,
        } => rebind(interp, bindings, next, top, body),
        Cont::Callee { args, span } => {
            let start = interp.stack.len();

            arguments(interp, value, args, 0, start, span)
        }
        Cont::Args {
            f,
            args,
            next,
            start,
            span,
        } => {
            interp.stack.push(value);

            arguments(interp, f, args, next, start, span)
        }
        Cont::Collect(mut state) => {
            match state.splice {
                true => {
                    let items = seq_items("~@", &value).map_err(|error| error.at(state.span))?;

                    interp
                        .allocate(items.len())
                        .map_err(|error| error.at(state.span))?;

                    state.values.extend(items.iter().cloned());

                    interp
                        .check_items(state.values.len())
                        .map_err(|error| error.at(state.span))?;
                }
                false => state.values.push(value),
            }

            collect(interp, state)
        }
        Cont::For(state) => iterate(interp, state, value),
        Cont::Key { slot, default } => keyed(interp, slot, &value, default),
        Cont::Def { index, span } => match interp.code.def(index).ty {
            Some(ty) => {
                push(interp, Cont::DefType { index, value, span })?;

                Ok(Mode::Eval(ty))
            }
            None => define(interp, index, Some(value)),
        },
        Cont::DefType {
            index,
            value: held,
            span,
        } => {
            let coerced = coerce(interp, &value, held).map_err(|error| error.at(span))?;

            define(interp, index, Some(coerced))
        }
        Cont::Struct { index, span } => {
            structure(interp, index, value).map_err(|error| error.at(span))
        }
        Cont::Drive { driver, span } => {
            let term = value.term();

            let step = match driver.resume(interp, value) {
                Ok(step) => step,
                Err(error) => {
                    if let Some(term) = term {
                        check::noted(interp, &[Value(Repr::Term(term))], &error);
                    }

                    return Err(error.at(span));
                }
            };

            drive(interp, step, span)
        }
        Cont::Compose { comp, next, span } => {
            let Some(next) = next.checked_sub(1) else {
                return Ok(Mode::Return(value));
            };

            let f = comp.composed()[next].clone();
            let start = interp.stack.len();

            push(interp, Cont::Compose { comp, next, span })?;

            interp.stack.push(value);

            call(interp, &f, start, span)
        }
        Cont::Instantiate { family, args, span } => {
            let ty = struct_type(family.ns, family.name, Some(family.clone()), args, &value)
                .map_err(|error| error.at(span))?;

            family.remember(&ty);

            Ok(Mode::Return(Value(Repr::Type(Type::Struct(ty)))))
        }
    }
}

fn leaf(interp: &mut Interpreter, id: ExprId) -> Result<Option<Value>> {
    let value = match *interp.code.node(id) {
        Node::Const(ref value) => Ok(value.clone()),
        Node::Local(slot) => Ok(local(interp, slot)),
        Node::Captured(index) => Ok(captured(interp, index)),
        Node::This => Ok(this(interp)),
        Node::Global(var) => global(interp, var),
        Node::Nth(slot, index) => nth(interp, slot, index),
        Node::Rest(slot, index) => rest(interp, slot, index),
        _ => return Ok(None),
    };

    let value = value.map_err(|error| error.at(interp.code.span(id)))?;

    interp.charge(1)?;

    Ok(Some(value))
}

fn sequence(interp: &mut Interpreter, ids: Slice<ExprId>, next: u32) -> Result<Mode> {
    let Some(&id) = interp.code.exprs(ids).get(next as usize) else {
        return Ok(Mode::Return(Value::NIL));
    };

    if next as usize + 1 < ids.len() {
        push(
            interp,
            Cont::Do {
                ids,
                next: next + 1,
            },
        )?;
    }

    Ok(Mode::Eval(id))
}

fn bind_all(
    interp: &mut Interpreter,
    binds: Slice<Bind>,
    mut next: u32,
    then: Option<ExprId>,
) -> Result<Mode> {
    loop {
        let Some(&bind) = interp.code.binds(binds).get(next as usize) else {
            return Ok(match then {
                Some(body) => Mode::Eval(body),
                None => Mode::Return(Value::NIL),
            });
        };

        next += 1;

        if bind.ty.is_none()
            && let Some(value) = leaf(interp, bind.value)?
        {
            check::named(interp, &value, bind.name)?;
            store(interp, bind.slot, value);

            continue;
        }

        push(interp, Cont::Binds { binds, next, then })?;
        push(interp, Cont::Assign { bind })?;

        return Ok(Mode::Eval(bind.value));
    }
}

fn fill(interp: &mut Interpreter, binding: Binding, value: Value) -> Result<Mode> {
    check::named(interp, &value, binding.name)?;

    typed(
        interp,
        binding.slot,
        binding.ty,
        binding.span,
        value,
        binding.destructure,
        binding.marks == Marks::SECRET,
    )
}

fn typed(
    interp: &mut Interpreter,
    slot: u32,
    ty: Option<ExprId>,
    span: Span,
    value: Value,
    destructure: Slice<Bind>,
    secret: bool,
) -> Result<Mode> {
    let Some(ty) = ty else {
        return settle(interp, slot, value, destructure);
    };

    match leaf(interp, ty)? {
        Some(ty) => {
            let value =
                coerce(interp, &ty, value).map_err(|error| error.withheld(secret).at(span))?;

            settle(interp, slot, value, destructure)
        }
        None => {
            push(
                interp,
                Cont::Coerce {
                    slot,
                    span,
                    value,
                    destructure,
                    secret,
                },
            )?;

            Ok(Mode::Eval(ty))
        }
    }
}

fn settle(
    interp: &mut Interpreter,
    slot: u32,
    value: Value,
    destructure: Slice<Bind>,
) -> Result<Mode> {
    store(interp, slot, value);

    bind_all(interp, destructure, 0, None)
}

fn fill_params(
    interp: &mut Interpreter,
    params: Slice<Binding>,
    mut next: u32,
    body: ExprId,
) -> Result<Mode> {
    loop {
        let Some(&binding) = interp.code.bindings(params).get(next as usize) else {
            return Ok(Mode::Eval(body));
        };

        next += 1;

        let at = frame(interp).base + binding.slot as usize;

        pinned_leaf(interp, binding, &interp.stack[at])?;

        if binding.ty.is_none() && binding.destructure.is_empty() {
            continue;
        }

        let value = mem::replace(&mut interp.stack[at], Value::NIL);

        push(interp, Cont::Params { params, next, body })?;

        return fill(interp, binding, value);
    }
}

/// Refuses the `^{:store :views}` on `binding` while check
/// runs unless `value` is the leaf the check seeds at it,
/// which only circuit and table parameters are.
fn pinned_leaf(interp: &Interpreter, binding: Binding, value: &Value) -> Result<()> {
    let Some(check) = interp.check.as_deref() else {
        return Ok(());
    };

    let Some(pin) = interp.pinned(binding.span) else {
        return Ok(());
    };

    let seeded = value
        .term()
        .is_some_and(|term| check.graph.data(term.id).seed.span == binding.span);

    let expects = match binding.marks {
        Marks::STATIC => WITNESS,
        _ => PINNED,
    };

    match seeded {
        true => Ok(()),
        false => Err(Error::from(Fault::Form(pin.key, expects)).at(pin.at)),
    }
}

fn loop_inits(
    interp: &mut Interpreter,
    inits: Slice<ExprId>,
    bindings: Slice<Binding>,
    mut next: u32,
    (body, unroll): (ExprId, u32),
    span: Span,
) -> Result<Mode> {
    loop {
        let init = interp.code.exprs(inits).get(next as usize).copied();
        let binding = interp.code.bindings(bindings).get(next as usize).copied();

        let (Some(init), Some(binding)) = (init, binding) else {
            if interp.check.is_some() {
                return table(interp, bindings, body, unroll, span);
            }

            push(interp, Cont::Loop { bindings, body })?;

            return Ok(Mode::Eval(body));
        };

        next += 1;

        if binding.ty.is_none()
            && binding.destructure.is_empty()
            && let Some(value) = leaf(interp, init)?
        {
            check::named(interp, &value, binding.name)?;
            store(interp, binding.slot, value);

            continue;
        }

        push(
            interp,
            Cont::Inits {
                inits,
                bindings,
                next,
                body: (body, unroll),
                span,
            },
        )?;

        push(interp, Cont::Fill { binding })?;

        return Ok(Mode::Eval(init));
    }
}

fn table(
    interp: &mut Interpreter,
    bindings: Slice<Binding>,
    body: ExprId,
    unroll: u32,
    span: Span,
) -> Result<Mode> {
    let base = frame(interp).base;
    let initials = interp
        .code
        .bindings(bindings)
        .iter()
        .map(|binding| interp.stack[base + binding.slot as usize].clone())
        .collect();

    let (index, entry) = check::enter(interp, bindings, span, initials, unroll)?;

    push(
        interp,
        Cont::Table {
            index,
            bindings,
            body,
        },
    )?;

    match entry {
        Entry::Concrete => Ok(Mode::Eval(body)),
        Entry::Pass(states) => passing(interp, bindings, body, states),
    }
}

fn passing(
    interp: &mut Interpreter,
    bindings: Slice<Binding>,
    body: ExprId,
    states: Vec<Value>,
) -> Result<Mode> {
    let top = interp.stack.len();

    interp.stack.extend(states);

    rebind(interp, bindings, 0, top, body)
}

fn recur(interp: &mut Interpreter, args: Slice<ExprId>, mut next: u32, span: Span) -> Result<Mode> {
    loop {
        let Some(&arg) = interp.code.exprs(args).get(next as usize) else {
            return deliver(interp, args.len()).map_err(|error| error.at(span));
        };

        next += 1;

        match leaf(interp, arg)? {
            Some(value) => interp.stack.push(value),
            None => {
                push(interp, Cont::Recur { args, next, span })?;
                return Ok(Mode::Eval(arg));
            }
        }
    }
}

fn deliver(interp: &mut Interpreter, count: usize) -> Result<Mode> {
    let top = interp.stack.len() - count;

    let target = interp.conts.iter().rposition(|cont| {
        !matches!(
            cont,
            Cont::Otherwise { .. } | Cont::Merge { .. } | Cont::Copy { .. }
        )
    });

    let Some(at) = target else {
        return Err(Fault::TailRecur.into());
    };

    let selecting = at + 1 < interp.conts.len();
    let carries = interp.check.is_some() && interp.stack[top..].iter().any(Value::holds_term);

    match interp.conts[at] {
        Cont::Table {
            index,
            bindings,
            body,
        } => looped(interp, index, bindings, body, top, at),
        Cont::Loop { bindings, body } => rebind(interp, bindings, 0, top, body),
        Cont::Body { params, body } if !selecting && !carries => {
            rebind(interp, params, 0, top, body)
        }
        Cont::Body { .. } => Err(Fault::FnRecur.into()),
        _ => Err(Fault::TailRecur.into()),
    }
}

fn looped(
    interp: &mut Interpreter,
    index: usize,
    bindings: Slice<Binding>,
    body: ExprId,
    top: usize,
    at: usize,
) -> Result<Mode> {
    let mut values = take(interp, top);

    let mode = match check::recur(interp, index, &mut values) {
        Ok(Recur::Iterate) => {
            interp.stack.append(&mut values);

            rebind(interp, bindings, 0, top, body)
        }
        Ok(Recur::Restart(states)) => {
            interp.conts.truncate(at + 1);

            passing(interp, bindings, body, states)
        }
        Ok(Recur::Marked(marker)) => Ok(Mode::Return(marker)),
        Ok(Recur::Unrolled) => {
            let base = frame(interp).base;
            let from = interp
                .code
                .bindings(bindings)
                .iter()
                .map(|binding| base + binding.slot as usize)
                .min()
                .unwrap_or(top);

            let saved = interp.stack[from..].to_vec();

            interp.stack.append(&mut values);

            push(interp, Cont::Copy { index, from, saved })
                .and_then(|()| rebind(interp, bindings, 0, top, body))
        }
        Err(error) => Err(error),
    };

    give(interp, values);

    mode
}

fn rebind(
    interp: &mut Interpreter,
    bindings: Slice<Binding>,
    mut next: u32,
    top: usize,
    body: ExprId,
) -> Result<Mode> {
    loop {
        let Some(&binding) = interp.code.bindings(bindings).get(next as usize) else {
            interp.stack.truncate(top);
            return Ok(Mode::Eval(body));
        };

        let value = mem::replace(&mut interp.stack[top + next as usize], Value::NIL);

        next += 1;

        if binding.ty.is_none() && binding.destructure.is_empty() {
            store(interp, binding.slot, value);
            continue;
        }

        push(
            interp,
            Cont::Rebind {
                bindings,
                next,
                top,
                body,
            },
        )?;

        return fill(interp, binding, value);
    }
}

fn arguments(
    interp: &mut Interpreter,
    f: Value,
    args: Slice<ExprId>,
    mut next: u32,
    start: usize,
    span: Span,
) -> Result<Mode> {
    loop {
        let Some(&arg) = interp.code.exprs(args).get(next as usize) else {
            return call(interp, &f, start, span);
        };

        next += 1;

        match leaf(interp, arg)? {
            Some(value) => interp.stack.push(value),
            None => {
                push(
                    interp,
                    Cont::Args {
                        f,
                        args,
                        next,
                        start,
                        span,
                    },
                )?;

                return Ok(Mode::Eval(arg));
            }
        }
    }
}

fn collect(interp: &mut Interpreter, mut state: Collecting) -> Result<Mode> {
    loop {
        let Some(&id) = interp.code.exprs(state.items).get(state.next as usize) else {
            let span = state.span;

            let value = match state.shape {
                Some(shape) => collection(interp, shape, state.values),
                None => map(interp, state.values),
            };

            return value.map(Mode::Return).map_err(|error| error.at(span));
        };

        state.next += 1;

        if let Node::Splice(inner) = *interp.code.node(id) {
            state.splice = true;

            push(interp, Cont::Collect(state))?;

            return Ok(Mode::Eval(inner));
        }

        match leaf(interp, id)? {
            Some(value) => state.values.push(value),
            None => {
                state.splice = false;

                push(interp, Cont::Collect(state))?;

                return Ok(Mode::Eval(id));
            }
        }
    }
}

fn clause(interp: &mut Interpreter, mut state: Iteration, index: u32) -> Result<Mode> {
    let Some(&next) = interp.code.clauses(state.clauses).get(index as usize) else {
        let body = state.body;

        state.wait = Wait::Body;

        push(interp, Cont::For(state))?;

        return Ok(Mode::Eval(body));
    };

    let (wait, mode) = match next {
        Clause::Each(coll, binding) => (Wait::Items(index, binding), Mode::Eval(coll)),
        Clause::When(test) => (Wait::When(index), Mode::Eval(test)),
        Clause::While(test) => (Wait::While(index), Mode::Eval(test)),
        Clause::Let(binds) => {
            state.wait = Wait::Let(index);

            push(interp, Cont::For(state))?;

            return bind_all(interp, binds, 0, None);
        }
    };

    state.wait = wait;

    push(interp, Cont::For(state))?;

    Ok(mode)
}

fn advance(interp: &mut Interpreter, mut state: Iteration) -> Result<Mode> {
    loop {
        let Some(cursor) = state.loops.last_mut() else {
            return Value::list(mem::take(&mut state.out)).map(Mode::Return);
        };

        if cursor.at == cursor.items.len() {
            state.loops.pop();
            continue;
        }

        let item = cursor.items.get(cursor.at)?;

        cursor.at += 1;

        let (clause, binding) = (cursor.clause, cursor.binding);

        state.wait = Wait::Bound(clause);

        push(interp, Cont::For(state))?;

        return fill(interp, binding, item);
    }
}

fn iterate(interp: &mut Interpreter, mut state: Iteration, value: Value) -> Result<Mode> {
    match state.wait {
        Wait::Items(index, binding) => {
            let items = Source::of("for", &value).map_err(|error| error.at(state.span))?;

            state.loops.push(Cursor {
                clause: index,
                binding,
                items,
                at: 0,
            });

            advance(interp, state)
        }
        Wait::Bound(index) | Wait::Let(index) => clause(interp, state, index + 1),
        Wait::When(index) => match truth(interp, &value)? {
            true => clause(interp, state, index + 1),
            false => advance(interp, state),
        },
        Wait::While(index) => match truth(interp, &value)? {
            true => clause(interp, state, index + 1),
            false => {
                state.loops.pop();

                advance(interp, state)
            }
        },
        Wait::Body => {
            state.out.push(value);
            interp
                .check_items(state.out.len())
                .map_err(|error| error.at(state.span))?;

            advance(interp, state)
        }
    }
}

fn keyed(
    interp: &mut Interpreter,
    slot: u32,
    key: &Value,
    default: Option<ExprId>,
) -> Result<Mode> {
    let source = interp.stack[frame(interp).base + slot as usize].clone();

    Ok(match (lookup(interp, "get", &source, key)?, default) {
        (Some(value), _) => Mode::Return(value),
        (None, Some(default)) => Mode::Eval(default),
        (None, None) => Mode::Return(Value::NIL),
    })
}

fn define(interp: &mut Interpreter, index: u32, value: Option<Value>) -> Result<Mode> {
    let def = interp.code.def(index);
    let (var, kind, meta, private) = (def.var, def.kind, def.meta.clone(), def.private);

    let value = match (kind, value) {
        (DefKind::Circuit, Some(value)) => Some(circuit(value)),
        (_, value) => value,
    };

    let found = interp.var_mut(var);

    if value.is_some() {
        found.value = value;
    }

    found.macro_ = kind == DefKind::Macro;
    found.private = private;
    found.meta = meta;

    Ok(Mode::Return(Value::NIL))
}

fn structure(interp: &mut Interpreter, index: u32, fields: Value) -> Result<Mode> {
    let def = interp.code.structure(index);

    let ty = match def.family {
        false => Type::Struct(struct_type(def.ns, def.name, None, Vec::new(), &fields)?),
        true => Type::Family(Family::new(def.ns, def.name, fields)?),
    };

    let var = interp.var_mut(def.var);

    var.value = Some(Value(Repr::Type(ty)));
    var.private = def.private;

    Ok(Mode::Return(Value::NIL))
}

fn closure(interp: &Interpreter, lambda: LambdaId) -> Result<Value> {
    let captures = interp.code.lambda(lambda).captures;
    let frame = frame(interp);

    let mut captured = Vec::with_capacity(captures.len());
    for &capture in interp.code.captures(captures) {
        captured.push(match capture {
            Capture::Local(slot) => interp.stack[frame.base + slot as usize].clone(),
            Capture::Captured(index) => frame.function.captured()[index as usize].clone(),
            Capture::This => Value(Repr::Fn(frame.function.clone())),
        });
    }

    let depth = depth_over(captured.iter())?;

    Ok(Value::func(Function::Closure(Closure {
        lambda,
        captured,
        depth,
    })))
}

fn call(interp: &mut Interpreter, f: &Value, start: usize, span: Span) -> Result<Mode> {
    let Repr::Fn(function) = &f.0 else {
        return call_value(interp, f, start, span);
    };

    match &**function {
        Function::Closure(_) => {
            if interp.check.is_some() {
                let mut args = take(interp, start);

                match check::called(interp, function, &args, span) {
                    Ok(Called::Inline) => {
                        interp.stack.append(&mut args);

                        give(interp, args);
                    }
                    Ok(Called::First {
                        table,
                        params,
                        floor,
                    }) => {
                        push(
                            interp,
                            Cont::Tabled {
                                table,
                                args,
                                floor,
                                span,
                            },
                        )?;

                        interp.stack.extend(params);
                    }
                    Ok(Called::Done(results)) => {
                        give(interp, args);
                        return Ok(Mode::Return(results));
                    }
                    Err(error) => {
                        give(interp, args);
                        return Err(error);
                    }
                }
            }

            invoke(interp, function.clone(), start, span, Some(span))
        }
        Function::Builtin(builtin) => builtin_call(interp, builtin, start, span),
        Function::Partial(inner, bound, _) => {
            interp.charge(bound.items().len() as u64)?;
            interp
                .stack
                .splice(start..start, bound.items().iter().cloned());

            call(interp, inner, start, span)
        }
        Function::Comp(..) => compose(interp, function, start, span),
        Function::Constantly(value) => {
            interp.stack.truncate(start);

            Ok(Mode::Return(value.clone()))
        }
        Function::Circuit(_) => {
            interp.stack.truncate(start);

            Err(Error::from(Fault::Form("circuit", "run, not call")).at(span))
        }
        Function::Native(bound) => {
            let args = take(interp, start);
            let result = match interp.check.is_some() {
                false => native::apply(interp, bound, &args),
                true => match check::called(interp, function, &args, span) {
                    Ok(Called::Done(results)) => Ok(results),
                    Ok(_) => {
                        Err(Fault::Form("defnative", "calls through the name it binds").into())
                    }
                    Err(error) => Err(error),
                },
            };

            give(interp, args);

            result.map(Mode::Return).map_err(|error| error.at(span))
        }
    }
}

fn invoke(
    interp: &mut Interpreter,
    function: Rc<Function>,
    start: usize,
    span: Span,
    site: Option<Span>,
) -> Result<Mode> {
    let (Function::Closure(closure) | Function::Circuit(closure)) = &*function else {
        interp.stack.truncate(start);

        return Err(Error::from(Fault::NotCallable(Tag::Fn)).at(span));
    };

    let lambda = interp.code.lambda(closure.lambda);
    let argc = interp.stack.len() - start;
    let fixed = lambda.params.len() - usize::from(lambda.variadic);

    if argc < fixed || (!lambda.variadic && argc > fixed) {
        interp.stack.truncate(start);

        return Err(Error::from(Fault::Arity {
            min: fixed as u32,
            max: (!lambda.variadic).then_some(fixed as u32),
            got: argc as u32,
        })
        .at(span));
    }

    if lambda.variadic {
        interp.allocate(argc - fixed)?;

        let rest: Vec<Value> = interp.stack.drain(start + fixed..).collect();

        let rest = match rest.is_empty() {
            true => Value::NIL,
            false => Value::list(rest)?,
        };

        interp.stack.push(rest);
    }

    interp
        .stack
        .resize(start + lambda.slots as usize, Value::NIL);

    interp.frames.push(Frame {
        base: start,
        function,
        call: site,
    });

    push(
        interp,
        Cont::Body {
            params: lambda.params,
            body: lambda.body,
        },
    )?;

    fill_params(interp, lambda.params, 0, lambda.body)
}

fn builtin_call(
    interp: &mut Interpreter,
    builtin: &'static Builtin,
    start: usize,
    span: Span,
) -> Result<Mode> {
    interp.charge(1)?;

    let args = take(interp, start);
    let got = args.len();

    let fits =
        got >= usize::from(builtin.min) && builtin.max.is_none_or(|max| got <= usize::from(max));

    let result = match (fits, builtin.op) {
        (false, _) => Err(Fault::Arity {
            min: u32::from(builtin.min),
            max: builtin.max.map(u32::from),
            got: got as u32,
        }
        .into()),
        (true, Op::Function(run)) => run(interp, &args, span).map(Mode::Return),
        (true, Op::Driver(begin)) => {
            begin(interp, &args, span).and_then(|step| drive(interp, step, span))
        }
        (true, Op::Macro(_)) => Err(Fault::Form(builtin.name, "expansion, not a call").into()),
    };

    if let Err(error) = &result {
        check::noted(interp, &args, error);
    }

    give(interp, args);

    result.map_err(|error| error.at(span))
}

fn drive(interp: &mut Interpreter, step: Step, span: Span) -> Result<Mode> {
    if !matches!(step, Step::Done(_)) {
        interp.charge(1)?;
    }

    match step {
        Step::Done(value) => Ok(Mode::Return(value)),
        Step::Call(f, argc, driver) => {
            let start = interp.stack.len() - argc;

            push(interp, Cont::Drive { driver, span })?;

            call(interp, &f, start, span)
        }
        Step::Tail(f, argc) => {
            let start = interp.stack.len() - argc;

            call(interp, &f, start, span)
        }
    }
}

fn compose(
    interp: &mut Interpreter,
    comp: &Rc<Function>,
    start: usize,
    span: Span,
) -> Result<Mode> {
    let Some(last) = comp.composed().last().cloned() else {
        let args = take(interp, start);

        let result = match args.as_slice() {
            [value] => Ok(Mode::Return(value.clone())),
            _ => Err(Error::from(Fault::Arity {
                min: 1,
                max: Some(1),
                got: args.len() as u32,
            })
            .at(span)),
        };

        give(interp, args);

        return result;
    };

    let next = comp.composed().len() - 1;

    push(
        interp,
        Cont::Compose {
            comp: comp.clone(),
            next,
            span,
        },
    )?;

    call(interp, &last, start, span)
}

fn call_value(interp: &mut Interpreter, f: &Value, start: usize, span: Span) -> Result<Mode> {
    if let Repr::Type(Type::Family(family)) = &f.0 {
        if let Some(ty) = family.instance(&interp.stack[start..], &mut interp.meter)? {
            let args = take(interp, start);
            give(interp, args);

            return Ok(Mode::Return(Value(Repr::Type(Type::Struct(ty)))));
        }

        let args = interp.stack[start..].to_vec();

        push(
            interp,
            Cont::Instantiate {
                family: family.clone(),
                args,
                span,
            },
        )?;

        return call(interp, &family.fields, start, span);
    }

    let args = take(interp, start);
    let result = applied(interp, f, &args, span);

    give(interp, args);

    result.map(Mode::Return).map_err(|error| error.at(span))
}

fn applied(interp: &mut Interpreter, f: &Value, args: &[Value], span: Span) -> Result<Value> {
    let arity = |min: u32, max: u32| -> Result<()> {
        match (min..=max).contains(&(args.len() as u32)) {
            true => Ok(()),
            false => Err(Fault::Arity {
                min,
                max: Some(max),
                got: args.len() as u32,
            }
            .into()),
        }
    };

    match &f.0 {
        Repr::Vector(seq) => {
            arity(1, 1)?;

            if args[0].term().is_some() {
                return check::ops::stream(interp, "vector", f, &args[0], span);
            }

            let at = index("vector", &args[0])?;

            seq.items().get(at).cloned().ok_or_else(|| {
                Fault::Index {
                    index: at as u64,
                    count: seq.items().len() as u64,
                }
                .into()
            })
        }
        Repr::Map(_) | Repr::Set(_) => {
            arity(1, 2)?;

            Ok(lookup(interp, "get", f, &args[0])?
                .unwrap_or_else(|| args.get(1).cloned().unwrap_or(Value::NIL)))
        }
        Repr::Keyword(_) => {
            arity(1, 2)?;

            Ok(lookup(interp, "get", &args[0], f)?
                .unwrap_or_else(|| args.get(1).cloned().unwrap_or(Value::NIL)))
        }
        Repr::Type(Type::Uint(1)) => {
            arity(2, 2)?;

            bit(interp, &args[0], &args[1], span)
        }
        _ => Err(Fault::NotCallable(Tag::of(f)).into()),
    }
}

fn push(interp: &mut Interpreter, cont: Cont) -> Result<()> {
    if interp.conts.len() >= interp.limits.depth {
        return Err(Fault::Depth(interp.limits.depth as u64).into());
    }

    interp.conts.push(cont);

    Ok(())
}

fn floor(interp: &Interpreter) -> Floor {
    Floor {
        conts: interp.conts.len(),
        frames: interp.frames.len(),
        stack: interp.stack.len(),
    }
}

/// Returns the running frame. Nodes run only inside one:
/// every run enters through `invoke`, which pushes it.
fn frame(interp: &Interpreter) -> &Frame {
    &interp.frames[interp.frames.len() - 1]
}

fn store(interp: &mut Interpreter, slot: u32, value: Value) {
    let at = frame(interp).base + slot as usize;
    interp.stack[at] = value;
}

fn local(interp: &Interpreter, slot: u32) -> Value {
    interp.stack[frame(interp).base + slot as usize].clone()
}

fn captured(interp: &Interpreter, index: u32) -> Value {
    frame(interp).function.captured()[index as usize].clone()
}

fn this(interp: &Interpreter) -> Value {
    Value(Repr::Fn(frame(interp).function.clone()))
}

fn global(interp: &Interpreter, var: VarId) -> Result<Value> {
    let found = interp.var(var);

    found
        .value
        .clone()
        .ok_or_else(|| Fault::Unbound(found.ns, found.name).into())
}

fn nth(interp: &Interpreter, slot: u32, index: u32) -> Result<Value> {
    let source = &interp.stack[frame(interp).base + slot as usize];

    match &source.0 {
        Repr::Nil => Ok(Value::NIL),
        Repr::List(seq) | Repr::Vector(seq) => Ok(seq
            .items()
            .get(index as usize)
            .cloned()
            .unwrap_or(Value::NIL)),
        _ => Err(destructuring(source)),
    }
}

fn rest(interp: &mut Interpreter, slot: u32, index: u32) -> Result<Value> {
    let source = interp.stack[frame(interp).base + slot as usize].clone();

    let items = match &source.0 {
        Repr::Nil => &[][..],
        Repr::List(seq) | Repr::Vector(seq) => seq.items(),
        _ => return Err(destructuring(&source)),
    };

    match items.get(index as usize..).filter(|rest| !rest.is_empty()) {
        Some(rest) => {
            interp.allocate(rest.len())?;

            Value::list(rest.to_vec())
        }
        None => Ok(Value::NIL),
    }
}

fn destructuring(source: &Value) -> Error {
    Fault::Argument {
        op: "vector binding",
        expected: "list or vector",
        got: Tag::of(source),
    }
    .into()
}

fn truth(interp: &mut Interpreter, value: &Value) -> Result<bool> {
    let held = value.truth();

    if let Err(error) = &held {
        check::noted(interp, std::slice::from_ref(value), error);
    }

    held
}

fn branch(
    interp: &mut Interpreter,
    test: &Value,
    then: ExprId,
    otherwise: ExprId,
    span: Span,
) -> Result<Mode> {
    let term = match test.test() {
        Ok(Truth::Known(true)) => return Ok(Mode::Eval(then)),
        Ok(Truth::Known(false)) => return Ok(Mode::Eval(otherwise)),
        Ok(Truth::Term(term)) => term,
        Err(error) => {
            if let Some(term) = test.term() {
                check::note(interp, term);
            }

            return Err(error);
        }
    };

    check::enter_arm(interp, term, true);

    push(
        interp,
        Cont::Otherwise {
            test: term,
            otherwise,
            span,
        },
    )?;

    Ok(Mode::Eval(then))
}

fn circuit(value: Value) -> Value {
    match &value.0 {
        Repr::Fn(function) => match &**function {
            Function::Closure(closure) => Value::func(Function::Circuit(Closure {
                lambda: closure.lambda,
                captured: closure.captured.clone(),
                depth: closure.depth,
            })),
            _ => value.clone(),
        },
        _ => value.clone(),
    }
}

fn collection(interp: &mut Interpreter, shape: Shape, values: Vec<Value>) -> Result<Value> {
    interp.check_items(values.len())?;

    match shape {
        Shape::List => Value::list(values),
        Shape::Vector => Value::vector(values),
        Shape::Set => {
            let mut members: Vec<Value> = Vec::with_capacity(values.len());
            for value in values {
                for member in &members {
                    if key_eq(member, &value, &mut interp.meter)? {
                        return Err(Fault::Duplicate.into());
                    }
                }

                members.push(value);
            }

            Ok(Value(Repr::Set(Set::new(members, None)?)))
        }
    }
}

fn map(interp: &mut Interpreter, values: Vec<Value>) -> Result<Value> {
    let mut entries: Vec<(Value, Value)> = Vec::with_capacity(values.len() / 2);
    let mut values = values.into_iter();

    while let (Some(key), Some(value)) = (values.next(), values.next()) {
        for (other, _) in &entries {
            if key_eq(other, &key, &mut interp.meter)? {
                return Err(Fault::Duplicate.into());
            }
        }

        entries.push((key, value));
    }

    Ok(Value(Repr::Map(Map::new(entries, None)?)))
}

fn headed(interp: &Interpreter, datum: Datum, head: Sym) -> Option<Items> {
    let Kind::List(items) = interp.forest.kind(datum) else {
        return None;
    };

    let &first = interp.forest.items(items).first()?;

    match interp.forest.kind(first) {
        Kind::Symbol(sym) if sym == head => Some(items),
        _ => None,
    }
}

fn take(interp: &mut Interpreter, start: usize) -> Vec<Value> {
    let mut args = interp.pool.pop().unwrap_or_default();
    args.extend(interp.stack.drain(start..));

    args
}

fn give(interp: &mut Interpreter, mut args: Vec<Value>) {
    args.clear();
    interp.pool.push(args);
}

fn expand_top(interp: &mut Interpreter, mut datum: Datum) -> Result<Datum> {
    while let Some(var) = macro_head(interp, datum)? {
        let span = interp.forest.span(datum);

        interp.charge(1)?;

        datum = expand_macro(interp, var, datum, span)?;
    }

    Ok(datum)
}

fn run_top(interp: &mut Interpreter, datum: Datum) -> Result<Value> {
    let lambda = analyze_top(interp, datum)?;
    let span = interp.code.lambda(lambda).span;

    let function = Rc::new(Function::Closure(Closure {
        lambda,
        captured: Vec::new(),
        depth: 1,
    }));

    launch(interp, function, &[], span)
}
