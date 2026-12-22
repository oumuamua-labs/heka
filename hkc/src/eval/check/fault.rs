// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::eval::Interpreter;
use crate::eval::fault::{Error, Fault, Tag, describe, type_word};
use crate::eval::term::Phase;
use crate::syntax::forest::Sym;

use super::MAX_PATHS;

/// Tells why the check stopped, or why a later
/// pass stopped on a fault the check also raises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CheckFault {
    /// Parameter of table function without type.
    TableParameter(Sym),

    /// Loop that runs on rows inside the body of unrolled loop.
    UnrollNested,

    /// Loop unrolled by this count whose copies take more paths than budget.
    UnrollPaths(u32),

    /// Check step taken outside the check, pass or copy it belongs to.
    Progress(&'static str),

    /// Term where operation needs static value,
    /// by the operation, what it needs and what came.
    Needs {
        op: &'static str,
        what: &'static str,
        got: Tag,
    },

    /// Vector read at witness index.
    WitnessIndex(Tag),

    /// Vector read at fixed index whose elements differ in shape.
    Ragged,

    /// Witness op that checks its operands, under witness condition, by name.
    CheckedUnderWitness(&'static str),

    /// Call of table function under witness condition,
    /// by the function's namespace and name.
    WitnessCall(Sym, Sym),

    /// Call of one table function in both arms of witness `if`.
    BothArms(Sym, Sym),

    /// `publish` of value the verifier computes, by its phase.
    Known(Phase),

    /// `commit` of static value.
    StaticCommit,

    /// Witness integer no width reaches, by the binding that holds it.
    OpenWidth(Option<Sym>),

    /// `hint` no constraint reads.
    UnreadHint,

    /// Loop binding whose shape changes between iterations.
    Grows(Option<Sym>),

    /// Loop binding with no type that holds values of this type,
    /// whose start or `recur` value is static integer.
    UntypedState(Option<Sym>, Tag),

    /// Loop whose every arm recurs.
    NoExit,

    /// Arms of selecting `if`, of two shapes.
    ArmShapes,

    /// Static integer arm of selecting `if` beside arm of this type.
    UntypedArm(Tag),

    /// `hint` under witness condition.
    HintUnderWitness,

    /// `hint` of static integer.
    IntegerHint,

    /// Static integer item of column that `nth`, `get` or
    /// call reads at fixed index, beside items of this type.
    UntypedItem(&'static str, Tag),

    /// Value with no circuit form in arm of selecting `if`.
    Unselectable(Tag),
}

impl CheckFault {
    /// Gives the message of the fault's diagnostic, without its notes.
    pub(crate) fn message(self, interp: &Interpreter) -> String {
        let name = |sym: Sym| interp.forest.name(sym);

        match self {
            Self::TableParameter(sym) => format!(
                "parameter `{}` of table must be typed: tables take their arguments over the bus",
                name(sym)
            ),
            Self::UnrollNested => String::from(
                "loop runs on rows inside an unrolled loop's body: an unrolled loop holds no loop",
            ),
            Self::UnrollPaths(count) => format!(
                "loop unrolled by {count} takes more than {MAX_PATHS} paths through its copies, \
                 each one its own gate and transitions"
            ),
            Self::Progress(what) => format!("internal: no {what} in progress"),
            Self::Needs { op, what, got } => {
                format!(
                    "`{op}` needs a static {what}, got {}",
                    describe(interp, got)
                )
            }
            Self::WitnessIndex(tag) => format!(
                "vector index must be static or fixed, got {}: secret indexing goes through RAM",
                describe(interp, tag)
            ),
            Self::Ragged => {
                String::from("elements of a vector read at a fixed index differ in shape")
            }
            Self::CheckedUnderWitness(op) => {
                let remedy = match op {
                    "+" | "inc" => "use `+%` or compute it before the `if`",
                    "-" | "dec" => "use `-%` or compute it before the `if`",
                    "*" => "use `*%` or compute it before the `if`",
                    _ => "compute it before the `if`",
                };

                format!(
                    "`{op}` under a witness condition: the circuit computes both arms, and its check \
                     would hold in the arm the condition skips; {remedy}"
                )
            }
            Self::WitnessCall(ns, sym) => format!(
                "call of `{}/{}` under a witness condition: a secret would decide which rows call it",
                name(ns),
                name(sym)
            ),
            Self::BothArms(ns, sym) => format!(
                "both arms of a witness `if` call `{}/{}`, doubling its table: \
                 select the arguments, then call once",
                name(ns),
                name(sym)
            ),
            Self::Known(phase) => format!(
                "`publish` takes a witness value, got a {} one: the verifier knows it already",
                phase.word()
            ),
            Self::StaticCommit => {
                String::from("`commit` takes a fixed or witness value, got a static one")
            }
            Self::OpenWidth(Some(sym)) => {
                format!(
                    "width of `{}` cannot be inferred: give it a type",
                    name(sym)
                )
            }
            Self::OpenWidth(None) => {
                String::from("width of this value cannot be inferred: give it a type")
            }
            Self::UnreadHint => String::from("no constraint reads this `hint`"),
            Self::Grows(Some(sym)) => format!(
                "loop binding `{}` changes shape between iterations: \
                 build it with `reduce` over a static range",
                name(sym)
            ),
            Self::Grows(None) => String::from(
                "loop binding changes shape between iterations: \
                 build it with `reduce` over a static range",
            ),
            Self::NoExit => String::from("loop never exits: every arm of its body recurs"),
            Self::ArmShapes => String::from("arms of a selecting `if` differ in shape"),
            Self::UntypedArm(tag) => {
                let ty = type_word(interp, tag);

                format!(
                    "selecting `if` joins a static integer arm to a {ty} one: \
                     give the integer its type, `(as {ty} ...)`"
                )
            }
            Self::HintUnderWitness => String::from(
                "`hint` under a witness condition: take the hint before the `if`, `(hint (if c a b))`",
            ),
            Self::IntegerHint => String::from(
                "`hint` takes words and field elements: give the static integer its type with `as`",
            ),
            Self::UntypedItem(op, tag) => {
                let ty = type_word(interp, tag);

                format!(
                    "`{op}` reads a fixed index of items joining a static integer to {ty}: \
                     give the integer its type, `(as {ty} ...)`"
                )
            }
            Self::UntypedState(sym, tag) => {
                let ty = type_word(interp, tag);
                let binding = match sym {
                    Some(sym) => format!("loop binding `{}`", name(sym)),
                    None => String::from("loop binding"),
                };

                format!(
                    "{binding} joins a static integer to {ty}: give the integer its type, \
                     `(as {ty} ...)`"
                )
            }
            Self::Unselectable(tag) => format!(
                "selecting `if` cannot choose {}: its arms hold bits, words, \
                 field elements and their collections",
                describe(interp, tag)
            ),
        }
    }
}

impl From<CheckFault> for Fault {
    fn from(fault: CheckFault) -> Self {
        Self::Check(fault)
    }
}

impl From<CheckFault> for Error {
    fn from(fault: CheckFault) -> Self {
        Fault::Check(fault).into()
    }
}
