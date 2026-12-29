// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::collections::HashMap;

use heka_rt::ast::{self, Constraints, Node};
use heka_rt::circuit::{Bound, Entry, Form, Ports, Wiring};
use heka_rt::codec::{self, Code, Reader};
use heka_rt::field::Limbs;
use heka_rt::plan::Placed;
use heka_rt::shape::range;
use hekate_math::Block256;
use hekate_program::constraint::builder::ConstraintSystem;
use hekate_program::constraint::{ConstraintAst, ConstraintExpr, ExprId};

use crate::eval::fault::Result;
use crate::eval::layout::{Expansion, Layout};

use super::{Assembly, column_type, intern, plan};

/// Files of one instance, its own and one per table in
/// table order, a table's empty where a native fills it.
#[derive(Debug, Default)]
pub(super) struct Files {
    pub(super) instance: Vec<u8>,
    pub(super) tables: Vec<Vec<u8>>,
}

impl Files {
    /// Lends the files to `read` as a package hands them to heka-rt.
    pub(super) fn lend<T>(&self, read: impl FnOnce(&codec::Files<'_>) -> T) -> T {
        let tables: Vec<&[u8]> = self.tables.iter().map(Vec::as_slice).collect();

        read(&codec::Files {
            instance: &self.instance,
            tables: &tables,
        })
    }

    /// Builds the constraints of every table from its file as
    /// `program()` does, and none for a table that a native fills.
    pub(super) fn constraints(
        &self,
    ) -> core::result::Result<Vec<ConstraintAst<Block256>>, codec::Fault> {
        let [_, wiring] = Reader::open(&self.instance)?;
        let Wiring { ports, .. } = wiring.whole()?;

        let mut built = Vec::with_capacity(self.tables.len());
        for (file, ports) in self.tables.iter().zip(&ports) {
            let cs = ConstraintSystem::new();

            if !file.is_empty() {
                let [mut form, _] = Reader::open(file)?;
                Form::read(&mut form)?;

                let labels: Vec<_> = ports.labels.iter().map(|label| intern(label)).collect();

                ast::replay(&cs, &mut form, &labels)?;
                form.end()?;
            }

            built.push(cs.build());
        }

        Ok(built)
    }
}

/// Writes the file of `table`, whose constraints `built` holds, and
/// gives it with the ports by which the instance wires the table.
pub(super) fn table(
    assembly: &Assembly,
    table: usize,
    built: &ConstraintAst<Block256>,
) -> Result<(Vec<u8>, Ports<'static>)> {
    let sheet = &assembly.sheets[table];
    let (constraints, labels) = constraints(built);

    let mut form = Vec::new();
    let mut lowered = Vec::new();

    Form {
        name: &sheet.name,
        entries: entries(&assembly.layout, table),
    }
    .write(&mut form);

    constraints.write(&mut form);
    plan::lower(assembly, table)?.write(&mut lowered);

    let bounds = assembly.pins.bounds[range(sheet.bounds)]
        .iter()
        .map(|bound| Bound {
            column: bound.column,
            row: bound.row,
            value: bound.value,
        })
        .collect();

    let endpoints = assembly.buses.endpoints[range(sheet.buses)]
        .iter()
        .map(|endpoint| endpoint.port.clone())
        .collect();

    let ports = Ports {
        bounds,
        endpoints,
        labels,
    };

    Ok((codec::file(&form, &lowered), ports))
}

/// Writes the file of the instance, `ports` holding those of each table.
pub(super) fn instance(assembly: &Assembly, ports: Vec<Ports<'static>>) -> Vec<u8> {
    let mut placed = Vec::new();
    let mut wiring = Vec::new();

    Placed {
        seats: (0..assembly.sheets.len())
            .map(|table| plan::seat(assembly, table))
            .collect(),
        slots: assembly.pins.slots.clone(),
    }
    .write(&mut placed);

    Wiring {
        keys: assembly.buses.labels(),
        ports,
    }
    .write(&mut wiring);

    codec::file(&placed, &wiring)
}

/// Gives the expander entries of `table` as `program()` records them.
pub(super) fn entries(layout: &Layout, table: usize) -> Vec<Entry> {
    layout
        .entries(table)
        .map(|(expansion, _)| match expansion {
            Expansion::PassThrough { count, storage } => Entry::PassThrough {
                count,
                ty: column_type(storage),
            },
            Expansion::ExpandBits { count, storage } => Entry::ExpandBits {
                count,
                ty: column_type(storage),
            },
            Expansion::ReusePassThrough { start, count } => {
                Entry::ReusePassThrough { start, count }
            }
            Expansion::ControlBits { count } => Entry::ControlBits { count },
        })
        .collect()
}

/// Gives `read` the arena place of each node that `expr` reads.
pub(super) fn each_operand(expr: &ConstraintExpr<Block256>, mut read: impl FnMut(usize)) {
    match expr {
        ConstraintExpr::Add(x, y) | ConstraintExpr::Mul(x, y) => {
            read(x.0 as usize);
            read(y.0 as usize);
        }
        ConstraintExpr::Scale(_, x) => read(x.0 as usize),
        ConstraintExpr::Sum(parts) => {
            for part in parts {
                read(part.0 as usize);
            }
        }
        ConstraintExpr::Cell(_) | ConstraintExpr::Const(_) => {}
    }
}

/// Lists the nodes the roots of `built` reach as `ast::replay`
/// builds them, with the labels the roots name by place.
fn constraints(built: &ConstraintAst<Block256>) -> (Constraints, Vec<&'static str>) {
    let count = built.arena.len();

    let mut live = vec![false; count];
    for root in &built.roots {
        live[root.0 as usize] = true;
    }

    for at in (0..count).rev() {
        if live[at] {
            each_operand(built.arena.get(ExprId(at as u32)), |operand| {
                live[operand] = true;
            });
        }
    }

    let mut constraints = Constraints::default();
    let mut index = vec![u32::MAX; count];
    let mut values: HashMap<Limbs, u32> = HashMap::new();

    for at in (0..count).filter(|&at| live[at]) {
        let here = constraints.nodes.len() as u32;

        let back = |node: &ExprId| here - index[node.0 as usize];

        let mut value = |value: Limbs| {
            *values.entry(value).or_insert_with(|| {
                constraints.values.push(value);

                constraints.values.len() as u32 - 1
            })
        };

        let node = match built.arena.get(ExprId(at as u32)) {
            ConstraintExpr::Cell(cell) if cell.next_row => Node::Next(cell.col_idx as u32),
            ConstraintExpr::Cell(cell) => Node::Col(cell.col_idx as u32),
            ConstraintExpr::Const(held) => Node::Constant(value(held.0)),
            ConstraintExpr::Add(x, y) => Node::Add(back(x), back(y)),
            ConstraintExpr::Mul(x, y) => Node::Mul(back(x), back(y)),
            ConstraintExpr::Scale(held, x) => Node::Scale(value(held.0), back(x)),
            ConstraintExpr::Sum(parts) => {
                constraints.terms.extend(parts.iter().map(back));

                Node::Sum(parts.len() as u32)
            }
        };

        index[at] = here;

        constraints.nodes.push(node);
    }

    let mut labels = Vec::new();
    let mut places: HashMap<&'static str, u32> = HashMap::new();

    for (root, &label) in built.roots.iter().zip(&built.labels) {
        let place = label.map(|label| {
            *places.entry(label).or_insert_with(|| {
                labels.push(label);

                labels.len() as u32 - 1
            })
        });

        constraints.roots.push((index[root.0 as usize], place));
    }

    (constraints, labels)
}
