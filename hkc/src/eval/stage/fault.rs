// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::eval::fault::{Error, Fault};

/// Tells why staging stopped on a fault no earlier pass raises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StageFault {
    /// Loop in another loop's body whose trip count differs between rows.
    TripChanges,

    /// Loop unrolled by this count, which its trip count is no multiple of.
    UnrollTrip(u32),

    /// Loop with no witness binding whose body computes witness values.
    SliceWitness,

    /// Effect or table call in loop with no witness binding.
    SliceEffect,

    /// Assertion of fixed value that fails.
    FixedAssertion,
}

impl StageFault {
    /// Gives the message of the fault's diagnostic, without its notes.
    pub(crate) fn message(self) -> String {
        match self {
            Self::TripChanges => String::from(
                "loop in another loop's body runs different numbers of rows from one row to the next",
            ),
            Self::UnrollTrip(count) => {
                format!("loop unrolled by {count} runs a trip count that is no multiple of {count}")
            }
            Self::SliceWitness => String::from(
                "loop with no witness binding computes witness values: type one of its bindings to give it rows",
            ),
            Self::SliceEffect => String::from(
                "effect or table call in loop with no witness binding: type one of its bindings to give it rows",
            ),
            Self::FixedAssertion => String::from("assertion of fixed value fails at compile time"),
        }
    }
}

impl From<StageFault> for Fault {
    fn from(fault: StageFault) -> Self {
        Self::Stage(fault)
    }
}

impl From<StageFault> for Error {
    fn from(fault: StageFault) -> Self {
        Fault::Stage(fault).into()
    }
}
