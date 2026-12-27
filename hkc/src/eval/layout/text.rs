// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fmt;

use heka_rt::shape::range;

use crate::eval::prim::Need;
use crate::eval::term::Scalar;
use crate::eval::types::uint_name;
use crate::eval::{Interpreter, VarId};

use super::{Expansion, Holder, Layout, Storage};

/// Layout shown as Heka data.
pub struct Text<'a> {
    pub(super) layout: &'a Layout,
    pub(super) interp: &'a Interpreter,
}

impl Text<'_> {
    fn name(&self, f: &mut fmt::Formatter<'_>, var: VarId) -> fmt::Result {
        let var = self.interp.var(var);
        let names = &self.interp.forest;

        write!(f, "{}/{}", names.name(var.ns), names.name(var.name))
    }
}

impl fmt::Display for Text<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let layout = self.layout;
        let tables = layout.schedule.staged().tables();

        for (table, plan) in tables.iter().zip(&layout.plans) {
            f.write_str("[:table ")?;
            self.name(f, table.var)?;
            writeln!(f, " {} {} {}]", plan.bytes, plan.physical, plan.virtuals)?;

            for at in range(plan.expansions) {
                match layout.expansions[at] {
                    Expansion::PassThrough { count, storage } => {
                        write!(f, "[:pass-through {count} {}", name(storage))?
                    }
                    Expansion::ExpandBits { count, storage } => {
                        write!(f, "[:expand-bits {count} {}", name(storage))?
                    }
                    Expansion::ReusePassThrough { start, count } => {
                        write!(f, "[:reuse-pass-through {start} {count}")?
                    }
                    Expansion::ControlBits { count } => write!(f, "[:control-bits {count}")?,
                }

                for holder in &layout.holders[range(layout.held[at])] {
                    match *holder {
                        Holder::Value { node, need, forced } => {
                            let ty = layout.schedule.staged().nodes()[node as usize].ty;
                            let mark = if forced { " :override" } else { "" };

                            write!(f, " [{node} ")?;
                            scalar(f, ty)?;
                            write!(f, " {}{mark}]", faces(need))?
                        }
                        Holder::Cells { node, count } => write!(f, " [{node} :cells {count}]")?,
                        Holder::Column { column } => write!(f, " [:column {column}]")?,
                        Holder::Gate { selector } => {
                            let selection = &layout.selection;

                            f.write_str(" [:gate")?;

                            let bands = selection.selectors[selector as usize];
                            for band in &selection.bands[range(bands)] {
                                match band.scope {
                                    Some(scope) => write!(f, " [{scope} ")?,
                                    None => f.write_str(" [nil ")?,
                                }

                                write!(f, "{} {} {}]", band.rows, band.from, band.to)?;
                            }

                            if let Some(run) = selection.blocks[selector as usize] {
                                write!(f, " :blocks {} {} {}", run.first, run.step, run.count)?;
                            }

                            f.write_str("]")?
                        }
                        Holder::OneHot { column, count } => {
                            write!(f, " [:column {column} :one-hot {count}]")?
                        }
                        Holder::Clock { owner, count } => {
                            write!(f, " [:loop {owner} :clock {count}]")?
                        }
                        Holder::Packed { node } => write!(f, " [{node} :packed]")?,
                        Holder::Tail { count } => write!(f, " [:tail {count}]")?,
                        Holder::Zero { count } => write!(f, " [:zero {count}]")?,
                        Holder::Link { column } => write!(f, " [:link {column}]")?,
                    }
                }

                f.write_str("]\n")?;
            }
        }

        Ok(())
    }
}

fn name(storage: Storage) -> &'static str {
    match storage {
        Storage::B8 => "b8",
        Storage::B16 => "b16",
        Storage::B32 => "b32",
        Storage::B64 => "b64",
        Storage::B128 => "b128",
    }
}

fn scalar(f: &mut fmt::Formatter<'_>, ty: Scalar) -> fmt::Result {
    match ty {
        Scalar::Word(width) => f.write_str(&uint_name(width)),
        Scalar::Field(tower) => f.write_str(tower.name()),
        Scalar::Int(var) => write!(f, "(integer {var})"),
    }
}

fn faces(need: Need) -> &'static str {
    match (need.word, need.bits) {
        (true, true) => ":both",
        (true, false) => ":word",
        (false, true) => ":bits",
        (false, false) => ":none",
    }
}
