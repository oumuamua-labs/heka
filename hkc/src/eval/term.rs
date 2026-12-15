// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use heka_rt::field::Tower;
use heka_rt::shape::Pack;

use crate::source::Span;
use crate::syntax::forest::Sym;

use super::fault::{Error, Fault, Result};
use super::prim::{self, Entry, Input};
use super::value::{Kind, Repr, Value};

/// When a value becomes known: at compile time, per row as
/// a public function of the row index, or to the prover alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Phase {
    /// A value known at compile time.
    Static,

    /// A public function of the row index, known per row.
    Fixed,

    /// A value only the prover knows.
    Witness,
}

impl Phase {
    pub(crate) fn word(self) -> &'static str {
        match self {
            Self::Static => "static",
            Self::Fixed => "fixed",
            Self::Witness => "witness",
        }
    }
}

/// The index of a term in the graph of a check.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct TermId(u32);

impl TermId {
    pub(crate) fn new(index: u32) -> Self {
        Self(index)
    }

    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }
}

/// The type of a term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scalar {
    /// A word of this width, a bit at width 1.
    Word(u8),

    /// An element of this field.
    Field(Tower),

    /// An integer of the width this variable of the graph holds.
    Int(u32),
}

impl Scalar {
    pub(crate) fn pack(self) -> Pack {
        match self {
            Self::Word(1) => Pack::Bit,
            Self::Field(tower) => Pack::Field(tower),
            Self::Word(_) | Self::Int(_) => Pack::Word,
        }
    }

    pub(crate) fn limbs(self) -> u32 {
        match self {
            Self::Field(tower) => tower.limbs(),
            Self::Word(_) | Self::Int(_) => 1,
        }
    }
}

/// A scalar the compiler cannot know: its id, type and phase.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Term {
    pub(crate) id: TermId,
    pub(crate) ty: Scalar,
    pub(crate) phase: Phase,
}

/// What a term computes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// A parameter before its type made it a value of terms.
    Placeholder,

    /// Leaf of circuit parameter or table argument,
    /// by its slot in its table's tape of inputs.
    Input(u32),

    /// A leaf of the state of a loop.
    State,

    /// The value a `hint` takes from the prover's computation.
    Hint,

    /// A prelude operation with a constraint form, by name.
    Prim(&'static str),

    /// The select `c·a + (1+c)·b` of its condition and two arms.
    Select,

    /// The element a fixed index reads from a vector, one per row.
    /// Staged graphs drop the index and keep the item each iteration reads.
    Stream,

    /// The element its fixed index, naming other items on other runs,
    /// reads from the vector its loop carries, in staged graphs only.
    Gather,

    /// A value forced into a column.
    Commit,

    /// The mark a `recur` leaves in an arm of a table's body.
    Recurred,

    /// Leaf of the result of one table call, indexed by its site
    /// in the check and by the call itself in staged graphs.
    Returned(u32),

    /// The value of this fixed column on the row, in staged graphs only.
    Column(u32),
}

/// An operand of a term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Arg {
    /// A term.
    Term(TermId),

    /// A static value, by its index among the graph's constants.
    Const(u32),
}

/// What gave a term its phase: the parameter,
/// loop binding or `hint` its operands come from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Seed {
    pub(crate) kind: SeedKind,
    pub(crate) name: Option<Sym>,
    pub(crate) span: Span,
}

/// The kind of value a seed is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SeedKind {
    /// A `^:secret` parameter.
    Secret,

    /// A `^:public` parameter.
    Public,

    /// A loop binding the circuit commits.
    State,

    /// A loop binding the public slice computes per row.
    Counter,

    /// A `hint`.
    Hint,

    /// Parameter of table function.
    Argument,

    /// Result of table call.
    Returned,
}

/// A term's operation, type, phase, span, seed and operands.
#[derive(Clone, Copy, Debug)]
pub(crate) struct TermData {
    pub(crate) op: Op,
    pub(crate) ty: Scalar,
    pub(crate) phase: Phase,
    pub(crate) span: Span,
    pub(crate) seed: Seed,

    args: (u32, u32),
}

/// A width variable of the graph.
#[derive(Clone, Copy, Debug)]
enum Width {
    /// Unknown, the root of a set of variables.
    Open { size: u32, computed: bool },

    /// A word of this width.
    Word(u8),

    /// An element of this field.
    Field(Tower),

    /// Joined to this variable, nearer the root.
    Link(u32),
}

/// The lengths of a graph's lists, which a rollback returns to.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Mark {
    terms: usize,
    args: usize,
    consts: usize,
    widths: usize,
    trail: usize,
}

/// The terms of one check, their operands and constants, and
/// the width variables of integers nothing has sized yet.
#[derive(Debug, Default)]
pub(crate) struct Graph {
    terms: Vec<TermData>,
    args: Vec<Arg>,
    consts: Vec<Value>,
    widths: Vec<Width>,
    trail: Vec<(u32, Width)>,
}

impl Graph {
    pub(crate) fn add(
        &mut self,
        op: Op,
        ty: Scalar,
        phase: Phase,
        span: Span,
        seed: Seed,
        args: &[Arg],
    ) -> Result<Term> {
        let id = u32::try_from(self.terms.len()).map_err(|_| Fault::Full)?;
        let start = u32::try_from(self.args.len()).map_err(|_| Fault::Full)?;
        let len = u32::try_from(args.len()).map_err(|_| Fault::Full)?;

        self.args.extend_from_slice(args);
        self.terms.push(TermData {
            op,
            ty,
            phase,
            span,
            seed,
            args: (start, len),
        });

        Ok(Term {
            id: TermId(id),
            ty,
            phase,
        })
    }

    pub(crate) fn arg(&mut self, value: &Value) -> Result<Arg> {
        if let Some(term) = value.term() {
            return Ok(Arg::Term(term.id));
        }

        let index = u32::try_from(self.consts.len()).map_err(|_| Fault::Full)?;

        self.consts.push(value.clone());

        Ok(Arg::Const(index))
    }

    pub(crate) fn data(&self, id: TermId) -> &TermData {
        &self.terms[id.0 as usize]
    }

    pub(crate) fn args(&self, id: TermId) -> &[Arg] {
        let (start, len) = self.terms[id.0 as usize].args;

        &self.args[start as usize..(start + len) as usize]
    }

    pub(crate) fn consts(&self) -> &[Value] {
        &self.consts
    }

    /// Looks up the entry of the primitive table for term `id` on its
    /// resolved types, `None` where the term's op has no constraint form.
    pub(crate) fn entry(&self, id: TermId, inputs: &mut Vec<Input>) -> Option<Entry> {
        let data = self.data(id);

        inputs.clear();

        for &arg in self.args(id) {
            let input = match arg {
                Arg::Term(term) => Input::Term(self.resolve(self.data(term).ty)),
                Arg::Const(at) => match &self.consts[at as usize].0 {
                    Repr::Word(word) => {
                        Input::Constant(Scalar::Word(word.width()), [u128::from(word.bits()), 0])
                    }
                    Repr::Field(field) => {
                        Input::Constant(Scalar::Field(field.tower()), field.coordinates())
                    }
                    Repr::Int(int) => Input::Int(int.unsigned()?),
                    _ => return None,
                },
            };

            inputs.push(input);
        }

        prim::entry(data.op, self.resolve(data.ty), inputs)
    }

    pub(crate) fn ids(&self) -> impl Iterator<Item = TermId> {
        (0..self.terms.len() as u32).map(TermId)
    }

    pub(crate) fn len(&self) -> usize {
        self.terms.len()
    }

    pub(crate) fn width(&mut self) -> Result<u32> {
        let var = u32::try_from(self.widths.len()).map_err(|_| Fault::Full)?;

        self.widths.push(Width::Open {
            size: 1,
            computed: false,
        });

        Ok(var)
    }

    /// Returns the type with its width variable followed to the end:
    /// the word or field type once the variable is known, its root if not.
    pub(crate) fn resolve(&self, ty: Scalar) -> Scalar {
        match ty {
            Scalar::Int(var) => {
                let root = self.root(var);

                match self.widths[root as usize] {
                    Width::Word(width) => Scalar::Word(width),
                    Width::Field(tower) => Scalar::Field(tower),
                    _ => Scalar::Int(root),
                }
            }
            _ => ty,
        }
    }

    /// Gives the width variable `var` the type `ty`,
    /// joining the two variables when `ty` is an integer's.
    pub(crate) fn fix(&mut self, var: u32, ty: Scalar) -> Result<()> {
        let root = self.root(var);

        let known = match ty {
            Scalar::Int(other) => return self.unify(root, other),
            Scalar::Word(width) => Width::Word(width),
            Scalar::Field(tower) => Width::Field(tower),
        };

        match (self.widths[root as usize], self.resolve(Scalar::Int(root))) {
            (Width::Open { computed: true, .. }, _) => Err(self.exact(root, ty)),
            (_, Scalar::Int(_)) => {
                self.set(root, known);
                Ok(())
            }
            (_, have) if have == ty => Ok(()),
            (_, have) => Err(Fault::Mismatch {
                expected: Kind::of(have).tag(),
                got: Kind::of(ty).tag(),
            }
            .into()),
        }
    }

    /// Records that integer arithmetic computes on the set
    /// of `var`, refusing the set once it has taken a type.
    pub(crate) fn compute(&mut self, var: u32) -> Result<()> {
        let root = self.root(var);
        match self.widths[root as usize] {
            Width::Open {
                computed: false,
                size,
            } => {
                self.set(
                    root,
                    Width::Open {
                        size,
                        computed: true,
                    },
                );

                Ok(())
            }
            Width::Open { .. } => Ok(()),
            _ => Err(self.exact(root, self.resolve(Scalar::Int(root)))),
        }
    }

    pub(crate) fn unify(&mut self, a: u32, b: u32) -> Result<()> {
        let (a, b) = (self.root(a), self.root(b));

        if a == b {
            return Ok(());
        }

        match (self.widths[a as usize], self.widths[b as usize]) {
            (
                Width::Open {
                    size: x,
                    computed: p,
                },
                Width::Open {
                    size: y,
                    computed: q,
                },
            ) => {
                let (child, root) = match x < y {
                    true => (a, b),
                    false => (b, a),
                };

                self.set(child, Width::Link(root));
                self.set(
                    root,
                    Width::Open {
                        size: x.saturating_add(y),
                        computed: p || q,
                    },
                );

                Ok(())
            }
            (Width::Open { .. }, _) => self.fix(a, self.resolve(Scalar::Int(b))),
            _ => self.fix(b, self.resolve(Scalar::Int(a))),
        }
    }

    pub(crate) fn mark(&self) -> Mark {
        Mark {
            terms: self.terms.len(),
            args: self.args.len(),
            consts: self.consts.len(),
            widths: self.widths.len(),
            trail: self.trail.len(),
        }
    }

    pub(crate) fn rollback(&mut self, mark: Mark) {
        while self.trail.len() > mark.trail {
            if let Some((var, before)) = self.trail.pop() {
                self.widths[var as usize] = before;
            }
        }

        self.terms.truncate(mark.terms);
        self.args.truncate(mark.args);
        self.consts.truncate(mark.consts);
        self.widths.truncate(mark.widths);
    }

    fn root(&self, mut var: u32) -> u32 {
        while let Width::Link(next) = self.widths[var as usize] {
            var = next;
        }

        var
    }

    fn set(&mut self, var: u32, width: Width) {
        self.trail.push((var, self.widths[var as usize]));

        self.widths[var as usize] = width;
    }

    fn exact(&self, root: u32, ty: Scalar) -> Error {
        let start = self.terms.iter().find_map(|data| match data.ty {
            Scalar::Int(var) if self.root(var) == root => Some(data.span),
            _ => None,
        });

        Fault::Exact {
            ty: Kind::of(ty).tag(),
            start,
        }
        .into()
    }
}
