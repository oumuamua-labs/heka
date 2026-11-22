// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use core::marker::PhantomData;

use crate::source::Span;
use crate::syntax::forest::Sym;

use super::VarId;
use super::fault::{Fault, Result};
use super::value::Value;

/// The index of a node in the code arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ExprId(u32);

/// The index of a lambda in the code arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LambdaId(u32);

/// A run of entries in one of the arena's lists.
#[derive(Debug)]
pub(crate) struct Slice<T> {
    start: u32,
    len: u32,
    entry: PhantomData<fn() -> T>,
}

impl<T> Slice<T> {
    pub(crate) const EMPTY: Self = Self {
        start: 0,
        len: 0,
        entry: PhantomData,
    };

    pub(crate) fn len(self) -> usize {
        self.len as usize
    }

    pub(crate) fn is_empty(self) -> bool {
        self.len == 0
    }
}

impl<T> Clone for Slice<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Slice<T> {}

/// What a node computes, with every name resolved to a slot or a var.
#[derive(Clone, Debug)]
pub(crate) enum Node {
    /// A literal, a quoted form or a folded call.
    Const(Value),

    /// A local of the running frame, by slot.
    Local(u32),

    /// A value the running closure captured, by index.
    Captured(u32),

    /// The running closure, which a named `fn` calls by its name.
    This,

    /// The value of a var when the node runs.
    Global(VarId),

    /// `(if test then else)`.
    If(ExprId, ExprId, ExprId),

    /// `(do forms...)`: the value of the last.
    Do(Slice<ExprId>),

    /// `(let [bindings] body)`.
    Let(Slice<Bind>, ExprId),

    /// `(loop [bindings] body)`: the initial values, the bindings,
    /// the body and the count of iterations `:unroll` packs in each row.
    Loop(Slice<ExprId>, Slice<Binding>, ExprId, u32),

    /// `(recur values...)`, which rebinds the innermost loop or function.
    Recur(Slice<ExprId>),

    /// `(fn [params] body)`, which builds a closure.
    Fn(LambdaId),

    /// A call of a function value on arguments.
    Call(ExprId, Slice<ExprId>),

    /// A list, vector or set of its items, where
    /// a `Splice` item adds the items of its value.
    Collect(Shape, Slice<ExprId>),

    /// A map of keys and values in alternation.
    Entries(Slice<ExprId>),

    /// The items of a value, spliced into the enclosing `Collect`.
    Splice(ExprId),

    /// `(for [clauses] body)`.
    For(Slice<Clause>, ExprId),

    /// `def`, `defmacro` or `defcircuit`, by index into the arena's definitions.
    Def(u32),

    /// `defstruct`, by index into the arena's structs.
    Struct(u32),

    /// Item `index` of the value in a slot, or nil past its end.
    Nth(u32, u32),

    /// The items of the value in a slot from `index` on, or nil.
    Rest(u32, u32),

    /// The value at a key of the value in a slot,
    /// or the value of the default node.
    Key(u32, ExprId, Option<ExprId>),
}

/// A slot filled with a value computed in the frame,
/// coerced to the type of its annotation.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Bind {
    pub(crate) slot: u32,
    pub(crate) value: ExprId,
    pub(crate) ty: Option<ExprId>,
    pub(crate) name: Option<Sym>,
}

/// A slot filled from outside the frame (an argument, a loop
/// value, a recur value), and the destructuring of what it holds.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Binding {
    pub(crate) slot: u32,
    pub(crate) ty: Option<ExprId>,
    pub(crate) destructure: Slice<Bind>,
    pub(crate) span: Span,
    pub(crate) name: Option<Sym>,
    pub(crate) marks: Marks,
}

/// The phase marks on a binding's name, one bit per mark.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Marks(u8);

impl Marks {
    pub(crate) const STATIC: Self = Self(1);
    pub(crate) const SECRET: Self = Self(2);
    pub(crate) const PUBLIC: Self = Self(4);

    pub(crate) fn with(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
}

/// An analyzed `fn`: its parameters, its frame
/// size, what it captures and its body.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Lambda {
    pub(crate) params: Slice<Binding>,
    pub(crate) variadic: bool,
    pub(crate) slots: u32,
    pub(crate) captures: Slice<Capture>,
    pub(crate) body: ExprId,
    pub(crate) span: Span,
}

/// Where a closure takes a captured value from when it is built.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Capture {
    /// A local of the frame that builds the closure.
    Local(u32),

    /// A value the building closure captured itself.
    Captured(u32),

    /// The building closure.
    This,
}

/// What one clause of a `for` does.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Clause {
    /// A binding of each item of a collection in turn.
    Each(ExprId, Binding),

    /// `:let [bindings]`.
    Let(Slice<Bind>),

    /// `:when test`, which skips the item when the test is false.
    When(ExprId),

    /// `:while test`, which ends the nearest `Each` when the test is false.
    While(ExprId),
}

/// A `def`, a `defmacro` or a `defcircuit`.
#[derive(Clone, Debug)]
pub(crate) struct Def {
    pub(crate) var: VarId,
    pub(crate) value: Option<ExprId>,
    pub(crate) ty: Option<ExprId>,
    pub(crate) kind: DefKind,
    pub(crate) meta: Value,
    pub(crate) private: bool,
}

/// What a definition binds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DefKind {
    /// `def`: a value.
    Value,

    /// `defmacro`: a function the analyzer calls on forms.
    Macro,

    /// `defcircuit`: an entry point.
    Circuit,
}

/// A `defstruct`: the var it binds, the struct's name and the
/// node that yields its field map, or for a family the function to it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct StructDef {
    pub(crate) var: VarId,
    pub(crate) ns: Sym,
    pub(crate) name: Sym,
    pub(crate) fields: ExprId,
    pub(crate) family: bool,
    pub(crate) private: bool,
}

/// The collection a `Collect` node builds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Shape {
    /// A list.
    List,

    /// A vector.
    Vector,

    /// A set.
    Set,
}

/// Every analyzed node of an interpreter, with the lists
/// the nodes refer to by slice, in the order the analyzer adds them.
#[derive(Debug, Default)]
pub(crate) struct Code {
    nodes: Vec<Node>,
    spans: Vec<Span>,
    ids: Vec<ExprId>,
    binds: Vec<Bind>,
    bindings: Vec<Binding>,
    clauses: Vec<Clause>,
    captures: Vec<Capture>,
    lambdas: Vec<Lambda>,
    defs: Vec<Def>,
    structs: Vec<StructDef>,
}

impl Code {
    pub(crate) fn push(&mut self, node: Node, span: Span) -> Result<ExprId> {
        let id = u32::try_from(self.nodes.len()).map_err(|_| Fault::Full)?;

        self.nodes.push(node);
        self.spans.push(span);

        Ok(ExprId(id))
    }

    pub(crate) fn node(&self, id: ExprId) -> &Node {
        &self.nodes[id.0 as usize]
    }

    pub(crate) fn span(&self, id: ExprId) -> Span {
        self.spans[id.0 as usize]
    }

    pub(crate) fn add_exprs(&mut self, ids: &[ExprId]) -> Result<Slice<ExprId>> {
        store(&mut self.ids, ids)
    }

    pub(crate) fn exprs(&self, slice: Slice<ExprId>) -> &[ExprId] {
        view(&self.ids, slice)
    }

    pub(crate) fn add_binds(&mut self, binds: &[Bind]) -> Result<Slice<Bind>> {
        store(&mut self.binds, binds)
    }

    pub(crate) fn binds(&self, slice: Slice<Bind>) -> &[Bind] {
        view(&self.binds, slice)
    }

    pub(crate) fn add_bindings(&mut self, bindings: &[Binding]) -> Result<Slice<Binding>> {
        store(&mut self.bindings, bindings)
    }

    pub(crate) fn bindings(&self, slice: Slice<Binding>) -> &[Binding] {
        view(&self.bindings, slice)
    }

    pub(crate) fn add_clauses(&mut self, clauses: &[Clause]) -> Result<Slice<Clause>> {
        store(&mut self.clauses, clauses)
    }

    pub(crate) fn clauses(&self, slice: Slice<Clause>) -> &[Clause] {
        view(&self.clauses, slice)
    }

    pub(crate) fn add_captures(&mut self, captures: &[Capture]) -> Result<Slice<Capture>> {
        store(&mut self.captures, captures)
    }

    pub(crate) fn captures(&self, slice: Slice<Capture>) -> &[Capture] {
        view(&self.captures, slice)
    }

    pub(crate) fn add_lambda(&mut self, lambda: Lambda) -> Result<LambdaId> {
        let id = u32::try_from(self.lambdas.len()).map_err(|_| Fault::Full)?;

        self.lambdas.push(lambda);

        Ok(LambdaId(id))
    }

    pub(crate) fn lambda(&self, id: LambdaId) -> Lambda {
        self.lambdas[id.0 as usize]
    }

    pub(crate) fn add_def(&mut self, def: Def) -> Result<u32> {
        let index = u32::try_from(self.defs.len()).map_err(|_| Fault::Full)?;

        self.defs.push(def);

        Ok(index)
    }

    pub(crate) fn def(&self, index: u32) -> &Def {
        &self.defs[index as usize]
    }

    pub(crate) fn add_struct(&mut self, def: StructDef) -> Result<u32> {
        let index = u32::try_from(self.structs.len()).map_err(|_| Fault::Full)?;

        self.structs.push(def);

        Ok(index)
    }

    pub(crate) fn structure(&self, index: u32) -> StructDef {
        self.structs[index as usize]
    }
}

fn store<T: Copy>(list: &mut Vec<T>, items: &[T]) -> Result<Slice<T>> {
    let start = u32::try_from(list.len()).map_err(|_| Fault::Full)?;
    let len = u32::try_from(items.len()).map_err(|_| Fault::Full)?;

    start.checked_add(len).ok_or(Fault::Full)?;

    list.extend_from_slice(items);

    Ok(Slice {
        start,
        len,
        entry: PhantomData,
    })
}

fn view<T>(list: &[T], slice: Slice<T>) -> &[T] {
    let start = slice.start as usize;

    &list[start..start + slice.len as usize]
}
