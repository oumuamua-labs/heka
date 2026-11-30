// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fmt;

use heka_rt::shape::{Settled, range};
use hekate_program::permutation::Side;

use crate::eval::layout::Gate;
use crate::eval::stage::text::shape;

use super::bus::Key;
use super::{Assembly, Kind};

/// Assembly shown as Heka data, one record per table followed by one
/// per root, fixed column, boundary, public slot and bus endpoint it holds.
pub struct Text<'a> {
    pub(super) assembly: &'a Assembly,
}

impl fmt::Display for Text<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let assembly = self.assembly;
        let values = &assembly.pins.values;

        for sheet in &assembly.sheets {
            let height = sheet.grid.height;

            writeln!(
                f,
                "[:table {} {} {} {}]",
                sheet.name, height.block, height.blocks, height.height
            )?;

            let degrees = &assembly.degrees[range(sheet.degrees)];
            for group in &assembly.written[range(sheet.written)] {
                for root in range(group.roots) {
                    write!(f, "[:root {:?} :{} ", group.label, keyword(group.kind))?;
                    gate(f, assembly, group.gate)?;
                    writeln!(f, " {}]", degrees[root])?;
                }
            }

            for pin in &assembly.pins.shapes[range(sheet.pins)] {
                write!(f, "[:fix {} ", pin.column)?;

                match pin.shape {
                    Settled::Constant([low, 0]) => write!(f, "(constant {low})")?,
                    Settled::Constant([low, high]) => write!(f, "(constant [{low} {high}])")?,
                    Settled::Shaped(settled) => {
                        let stores = (
                            &values.store,
                            values.runs.as_slice(),
                            values.rows.as_slice(),
                        );

                        shape(f, settled, pin.ty, stores)?
                    }
                }

                f.write_str("]\n")?;
            }

            for bound in &assembly.pins.bounds[range(sheet.bounds)] {
                writeln!(
                    f,
                    "[:boundary {} {} {}]",
                    bound.column, bound.row, bound.value
                )?;
            }

            let slots = &assembly.pins.slots[range(sheet.slots)];
            for (slot, &(column, row)) in slots.iter().enumerate() {
                writeln!(f, "[:slot {slot} {column} {row}]")?;
            }

            for endpoint in &assembly.buses.endpoints[range(sheet.buses)] {
                let side = match endpoint.side {
                    Side::Request => "request",
                    Side::Response => "response",
                };

                write!(
                    f,
                    "[:bus {} :{side} {} [",
                    endpoint.bus.name(),
                    endpoint.selector
                )?;

                for (slot, &key) in assembly.buses.keys(endpoint).iter().enumerate() {
                    if slot > 0 {
                        f.write_str(" ")?;
                    }

                    match key {
                        Key::Column(column) => write!(f, "{column}")?,
                        Key::Constant(value) => write!(f, "(constant {value})")?,
                    }
                }

                f.write_str("]]\n")?;
            }
        }

        Ok(())
    }
}

fn keyword(kind: Kind) -> &'static str {
    match kind {
        Kind::Entry(_) => "entry",
        other => other.word(),
    }
}

fn gate(f: &mut fmt::Formatter<'_>, assembly: &Assembly, gate: Gate) -> fmt::Result {
    match gate {
        Gate::Always => f.write_str(":always"),
        Gate::Never => f.write_str(":never"),
        Gate::Bit(selector) => write!(f, "(bit {})", assembly.placed.gates[selector as usize]),
    }
}
