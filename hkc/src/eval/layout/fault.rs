// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hekate_core::errors;

use crate::eval::fault::{Error, Fault};

/// Tells why layout stopped, or why a later
/// pass stopped on a fault layout also raises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LayoutFault {
    /// Witness op with no constraint form on its operand types.
    Lowering(&'static str),

    /// Entry of witness op that counts the op's
    /// arguments differently, compiler fault.
    Miscount(&'static str),

    /// Entry of witness op that refuses the faces layout planned.
    Faces(&'static str),

    /// Entry of witness op whose operands or cells
    /// an atom of hekate refuses, compiler fault.
    Shape {
        op: &'static str,
        error: errors::Error,
    },

    /// Table whose bytes per row pass the `:budget` of its
    /// definition, `cuts` of its values cut for the terms they save.
    Budget { bytes: u32, budget: u32, cuts: u32 },

    /// Value the named reader reads on no row of its scope.
    Unready(&'static str),

    /// Fixed column whose rows come out of order or past their block.
    Rows,

    /// Tape slot of the main table that three readers read, compiler fault.
    Crowded(usize),

    /// Tape slot of the main table that one reader reads twice, compiler fault.
    Reread(usize),

    /// Bind of tape reader that layout found no selector for, compiler fault.
    Unselected,
}

impl LayoutFault {
    /// Gives the message of the fault's diagnostic, without its notes.
    pub(crate) fn message(self) -> String {
        match self {
            Self::Lowering(op) => format!("`{op}` has no constraint form on these operand types"),
            Self::Miscount(op) => {
                format!("internal: entry of `{op}` counts its arguments other than its node does")
            }
            Self::Faces(op) => {
                format!("internal: entry of `{op}` refuses the faces layout planned")
            }
            Self::Shape { op, error } => {
                format!("internal: hekate refuses what entry of `{op}` hands it: {error}")
            }
            Self::Budget {
                bytes,
                budget,
                cuts: 0,
            } => format!("table takes {bytes} bytes per row, past its `:budget` of {budget}"),
            Self::Budget {
                bytes,
                budget,
                cuts,
            } => format!(
                "table takes {bytes} bytes per row, past its `:budget` of {budget}, with cuts in \
                 {cuts} of its values, fewer under a higher `:terms-per-cell`"
            ),
            Self::Unready(reader) => {
                format!("internal: schedule placed no row for the value `{reader}` reads")
            }
            Self::Rows => {
                String::from("internal: fixed column fills rows out of order or past their block")
            }
            Self::Crowded(slot) => {
                format!("internal: three readers read slot {slot} of main table's tape")
            }
            Self::Reread(slot) => {
                format!("internal: one reader reads slot {slot} of main table's tape twice")
            }
            Self::Unselected => {
                String::from("internal: layout found no selector for rows of tape bind")
            }
        }
    }
}

impl From<LayoutFault> for Fault {
    fn from(fault: LayoutFault) -> Self {
        Self::Layout(fault)
    }
}

impl From<LayoutFault> for Error {
    fn from(fault: LayoutFault) -> Self {
        Fault::Layout(fault).into()
    }
}
