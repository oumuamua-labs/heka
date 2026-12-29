// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fmt;

use heka_rt::circuit::{Bus, Key};
use heka_rt::shape::{Settled, range};
use hekate_program::permutation::Side;

use crate::eval::layout::Gate;
use crate::eval::stage::text::shape;

use super::Assembly;
use super::formulas::Formulas;
use super::names::Names;

/// Assembly as Heka data, one record per table, then one per root, fixed
/// column, boundary, public slot and bus endpoint. With formulas, records
/// name the columns and shared nodes, and each root ends on its formula.
pub struct Text<'a> {
    pub(super) assembly: &'a Assembly,
    pub(super) formulas: Vec<Formulas<'a>>,
}

impl fmt::Display for Text<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let assembly = self.assembly;
        let values = &assembly.pins.values;

        let services: Vec<&str> = assembly
            .linked()
            .map(|linked| (linked.service)().bus_id)
            .collect();

        for (table, sheet) in assembly.sheets.iter().enumerate() {
            let height = sheet.grid.height;
            let formulas = self.formulas.get(table);

            let named = |column| Named {
                names: formulas.map(|formulas| &formulas.names),
                column,
            };

            writeln!(
                f,
                "[:table {} {} {} {}]",
                sheet.name, height.block, height.blocks, height.height
            )?;

            if let Some(formulas) = formulas {
                write!(f, "{}", formulas.names)?;
            }

            let degrees = &assembly.degrees[range(sheet.degrees)];
            for group in &assembly.written[range(sheet.written)] {
                for root in range(group.roots) {
                    for (number, piece) in formulas.into_iter().flat_map(|held| held.pieces(root)) {
                        writeln!(f, "[:let ${number} {piece}]")?;
                    }

                    write!(f, "[:root {:?} :{} ", group.label, group.kind.keyword())?;

                    match group.gate {
                        Gate::Always => f.write_str(":always")?,
                        Gate::Never => f.write_str(":never")?,
                        Gate::Bit(selector) => {
                            let gate = assembly.placed.gates[selector as usize];
                            write!(f, "(bit {})", named(gate))?;
                        }
                    }

                    write!(f, " {}", degrees[root])?;

                    if let Some(formulas) = formulas {
                        write!(f, " {}", formulas.root(root))?;
                    }

                    f.write_str("]\n")?;
                }
            }

            for pin in &assembly.pins.shapes[range(sheet.pins)] {
                write!(f, "[:fix {} ", named(pin.column))?;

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
                    named(bound.column),
                    bound.row,
                    bound.value
                )?;
            }

            let slots = &assembly.pins.slots[range(sheet.slots)];
            for (slot, &(column, row)) in slots.iter().enumerate() {
                writeln!(f, "[:slot {slot} {} {row}]", named(column))?;
            }

            for endpoint in &assembly.buses.endpoints[range(sheet.buses)] {
                let port = &endpoint.port;

                let bus = match port.bus {
                    Bus::Table(name) | Bus::Tape(name) => name,
                    Bus::Native(native) => services[native as usize],
                };

                let side = match port.side {
                    Side::Request => "request",
                    Side::Response => "response",
                };

                write!(f, "[:bus {bus} :{side} {} [", named(port.selector))?;

                for (slot, &key) in port.keys.iter().enumerate() {
                    if slot > 0 {
                        f.write_str(" ")?;
                    }

                    match key {
                        Key::Column(column) => write!(f, "{}", named(column))?,
                        Key::Constant(value) => write!(f, "(constant {value})")?,
                        Key::Row => f.write_str(":row")?,
                    }
                }

                f.write_str("]]\n")?;
            }
        }

        Ok(())
    }
}

/// Column by its name where the table has names, by its number elsewhere.
struct Named<'a> {
    names: Option<&'a Names<'a>>,
    column: u32,
}

impl fmt::Display for Named<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.names {
            Some(names) => f.write_str(names.column(self.column as usize)),
            None => write!(f, "{}", self.column),
        }
    }
}
