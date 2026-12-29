// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use heka_rt::{codec, fill};
use hekate_core::errors;

use crate::eval::Interpreter;
use crate::eval::fault::{Error, Fault, Tag};
use crate::eval::layout::BUDGET;
use crate::eval::layout::fault::LayoutFault;
use crate::syntax::forest::Sym;

/// Tells why assembly stopped on a fault no earlier pass raises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum AssemblyFault {
    /// Constraint whose degree passes the budget layout plans.
    Degree(u32),

    /// Name or type of the circuit with no Rust form `hkc build` prints.
    Rust(&'static str),

    /// Name of parameter, record field or struct left with characters
    /// Rust refuses once its uppercase letters and `-` are mapped.
    RustName(Sym),

    /// Name printing as Rust name another name of the emitted file takes.
    RustClash(Sym),

    /// Refusal of one of hekate's circuit validators.
    Circuit(errors::Error),

    /// Value the named reader reads with no column placed.
    Unplaced(&'static str),

    /// Column layout reads whole that one value does not fill alone.
    Reused,

    /// Witness cell its trace does not hold.
    Trace,

    /// Table the schedule gave height that is no power of two.
    Height,

    /// Main table the schedule gave no rows.
    NoRows,

    /// Mounted table the schedule gave other height than its host.
    MountRows(u32),

    /// Native table without hooks.
    Unhooked(u32),

    /// Native table with blocks no call answers.
    Unanswered(u32),

    /// Native table filling other count of traces than its native's tables.
    NativeTables(u32),

    /// Refusal of the hooks of native `table`.
    NativeHook { table: u32, error: errors::Error },

    /// File of the instance that heka-rt refuses to read.
    File(codec::Fault),
}

impl AssemblyFault {
    /// Gives the message of the fault's diagnostic, without its notes.
    pub(crate) fn message(self, interp: &Interpreter) -> String {
        let name = |sym: Sym| interp.forest.name(sym);

        match self {
            Self::Degree(degree) => format!(
                "internal: constraint of degree {degree} passes the budget of {BUDGET} layout plans for"
            ),
            Self::Rust(what) => format!("{what} has no Rust form for `hkc build` to print"),
            Self::RustName(sym) => format!(
                "`{}` has no Rust name: `hkc build` takes letters, digits, `-` and `_` \
                 with no digit first, a record name opening with a letter, \
                 and refuses `_`, `self`, `super` and `crate`",
                name(sym)
            ),
            Self::RustClash(sym) => format!(
                "`{}` prints as a Rust name another name of the emitted file takes",
                name(sym)
            ),
            Self::Circuit(error) => format!("hekate refuses the circuit: {error}"),
            Self::Unplaced(reader) => {
                format!("internal: layout placed no column for the value `{reader}` reads")
            }
            Self::Reused => String::from(
                "internal: layout reads column whole that one value does not fill alone",
            ),
            Self::Trace => String::from("internal: witness cell outside its trace"),
            Self::Height => String::from("internal: table height is no power of two"),
            Self::NoRows => String::from("internal: main table has no rows"),
            Self::MountRows(table) => {
                format!("internal: mounted table {table} and its host differ in height")
            }
            Self::Unhooked(table) => format!("internal: native table {table} has no hooks"),
            Self::Unanswered(table) => {
                format!("internal: native table {table} has blocks no call answers")
            }
            Self::NativeTables(table) => format!(
                "internal: native table {table} fills other count of traces than its native's tables"
            ),
            Self::NativeHook { table, error } => {
                format!("internal: hooks of native table {table} refuse: {error}")
            }
            Self::File(fault) => format!("internal: {fault}"),
        }
    }
}

impl From<AssemblyFault> for Fault {
    fn from(fault: AssemblyFault) -> Self {
        Self::Assembly(fault)
    }
}

impl From<AssemblyFault> for Error {
    fn from(fault: AssemblyFault) -> Self {
        Fault::Assembly(fault).into()
    }
}

impl From<fill::Error> for Fault {
    fn from(error: fill::Error) -> Self {
        match error {
            fill::Error::Rows => Self::Assembly(AssemblyFault::Height),
            fill::Error::Trace => Self::Assembly(AssemblyFault::Trace),
            fill::Error::Miscount => Self::Layout(LayoutFault::Miscount("call")),
            fill::Error::Inputs { expected, got } => Self::Length {
                expected: u64::from(expected),
                got: u64::from(got),
            },
            fill::Error::NoRows => Self::Assembly(AssemblyFault::NoRows),
            fill::Error::Wide { width } => Self::SecretDoesNotFit {
                into: Tag::Word(width),
            },
            fill::Error::Mount { table } => Self::Assembly(AssemblyFault::MountRows(table)),
            fill::Error::Narrowing => Self::Layout(LayoutFault::Lowering("as")),
            fill::Error::Unhooked { table } => Self::Assembly(AssemblyFault::Unhooked(table)),
            fill::Error::Unanswered { table } => Self::Assembly(AssemblyFault::Unanswered(table)),
            fill::Error::Tables { table } => Self::Assembly(AssemblyFault::NativeTables(table)),
            fill::Error::Hook { table, error } => {
                Self::Assembly(AssemblyFault::NativeHook { table, error })
            }
            fill::Error::File(fault) => Self::Assembly(AssemblyFault::File(fault)),
        }
    }
}
