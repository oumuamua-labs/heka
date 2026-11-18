// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod demand;
mod place;
mod text;

pub use text::Text;

use super::Interpreter;
use super::fault::Result;
use super::prim::Need;
use super::schedule::Schedule;
use super::stage::range;
use crate::source::Span;

/// Bindings that `^{:store :views}` attaches to, as refusals name them.
pub(crate) const PINNED: &str = "name of circuit or table parameter, or of loop binding";

/// What `^{:store :views}` expects of binding that stays static or fixed.
pub(crate) const WITNESS: &str = "witness binding";

/// Column type of one committed column, bit columns aside, which `ControlBits` holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Storage {
    B8,
    B16,
    B32,
    B64,
    B128,
}

impl Storage {
    pub fn bits(self) -> u32 {
        match self {
            Self::B8 => 8,
            Self::B16 => 16,
            Self::B32 => 32,
            Self::B64 => 64,
            Self::B128 => 128,
        }
    }

    pub fn bytes(self) -> u32 {
        self.bits() / 8
    }
}

/// One entry of table's expander, in the order hekate's expander takes them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expansion {
    /// `count` columns that constraints read whole.
    PassThrough { count: u32, storage: Storage },

    /// `count` columns, `B8` to `B64`, that constraints read bit by bit.
    ExpandBits { count: u32, storage: Storage },

    /// Whole view of `count` columns committed from physical column
    /// `start`, all inside one earlier entry that commits them.
    ReusePassThrough { start: u32, count: u32 },

    /// `count` bit columns holding fixed selectors and fixed bits.
    ControlBits { count: u32 },
}

impl Expansion {
    fn physical(self) -> u32 {
        match self {
            Self::PassThrough { count, .. }
            | Self::ExpandBits { count, .. }
            | Self::ControlBits { count } => count,
            Self::ReusePassThrough { .. } => 0,
        }
    }

    fn virtuals(self) -> u32 {
        match self {
            Self::ExpandBits { count, storage } => count * storage.bits(),
            Self::PassThrough { count, .. }
            | Self::ReusePassThrough { count, .. }
            | Self::ControlBits { count } => count,
        }
    }

    fn bytes(self) -> u32 {
        match self {
            Self::PassThrough { count, storage } | Self::ExpandBits { count, storage } => {
                count * storage.bytes()
            }
            Self::ControlBits { count } => count,
            Self::ReusePassThrough { .. } => 0,
        }
    }
}

/// Storage and faces pinned on one binding by `^{:store :views}`,
/// each beside its key's span. `binding` is the name's span, which
/// every leaf it binds carries, `at` and `key` the first key's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Override {
    pub(crate) binding: Span,
    pub(crate) at: Span,
    pub(crate) key: &'static str,
    pub(crate) store: Option<(Storage, Span)>,
    pub(crate) views: Option<(Need, Span)>,
}

/// What one expander entry holds, in the order it holds them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Holder {
    /// Value of node `node`, which its readers take through faces
    /// `need`, its place decided by the author where `forced`.
    Value { node: u32, need: Need, forced: bool },

    /// The `count` cells that the entry of node `node` commits here.
    Cells { node: u32, count: u32 },

    /// Fixed column `column` of the staged graph.
    Column { column: u32 },

    /// Selector `column` placed on row `row` of each block it gates alone.
    Gate { column: u32, row: u32 },

    /// One-hot bits of fixed column `column`, one per distinct nonzero value.
    OneHot { column: u32, count: u32 },

    /// Whole column of narrow word `node`, defined as the packing of its bits.
    Packed { node: u32 },

    /// Bits of witness arena or column past its values, held at zero by one root.
    Tail { count: u32 },

    /// Bits of fixed arena or fixed word that no value uses, fixed at zero.
    Zero { count: u32 },
}

#[derive(Clone, Copy, Debug)]
struct Plan {
    expansions: (u32, u32),
    physical: u32,
    virtuals: u32,
    bytes: u32,
}

/// Physical columns of every table of one schedule, each expander
/// entry with the values, cells and fixed columns it holds.
#[derive(Debug)]
pub struct Layout {
    schedule: Schedule,
    plans: Vec<Plan>,
    expansions: Vec<Expansion>,
    held: Vec<(u32, u32)>,
    holders: Vec<Holder>,
}

impl Layout {
    /// Shows the layout as Heka data, one record per table
    /// followed by one per expander entry of the table.
    pub fn render<'a>(&'a self, interp: &'a Interpreter) -> Text<'a> {
        Text {
            layout: self,
            interp,
        }
    }

    /// Expander entries of table `table`, in staging's table order,
    /// as hekate's expander takes them, `None` past the last table.
    pub fn expansions(&self, table: usize) -> Option<&[Expansion]> {
        let plan = self.plans.get(table)?;

        Some(&self.expansions[range(plan.expansions)])
    }
}

/// Lays out every table of `schedule`, refusing at
/// its span each witness op with no constraint form or
/// miscounted entry, and each override it cannot honor.
pub(crate) fn layout(schedule: Schedule, overrides: &[Override]) -> Result<Layout> {
    let demand = demand::Demand::new(&schedule, overrides)?;

    Ok(place::place(schedule, &demand))
}
