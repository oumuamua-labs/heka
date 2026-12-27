// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::collections::HashMap;
use std::fmt;

use heka_rt::field::Tower;
use heka_rt::shape::range;

use crate::eval::Interpreter;
use crate::eval::layout::{Band, Expansion, Holder};
use crate::eval::term::{Op, Scalar};
use crate::eval::types::uint_name;
use crate::source::Span;

use super::Assembly;

/// Values one hint form leaves free in a table,
/// by type in the order its terms meet them.
struct Form {
    span: Span,
    counts: Vec<(Scalar, u64)>,
}

/// Every table of one assembly with its rows and bytes per row,
/// expander entries and values, roots and highest degree, pins,
/// public slots and the values its hints leave free.
pub struct Report<'a> {
    pub(super) assembly: &'a Assembly,
    pub(super) interp: &'a Interpreter,
}

impl Report<'_> {
    fn holder(&self, f: &mut fmt::Formatter<'_>, holder: Holder) -> fmt::Result {
        match holder {
            Holder::Value { node, .. } => self.value(f, node),
            Holder::Cells { node, count } => {
                self.value(f, node)?;
                write!(f, " cells {count}")
            }
            Holder::Column { column } => write!(f, "fixed {column}"),
            Holder::Gate { .. } => f.write_str("gate"),
            Holder::OneHot { column, count } => write!(f, "one-hot {count} of fixed {column}"),
            Holder::Clock { owner, count } => write!(f, "clock {count} of loop {owner}"),
            Holder::Packed { node } => {
                self.value(f, node)?;
                f.write_str(" packed")
            }
            Holder::Tail { count } => write!(f, "tail {count}"),
            Holder::Zero { count } => write!(f, "zero {count}"),
            Holder::Link { column } => write!(f, "link {column}"),
        }
    }

    fn value(&self, f: &mut fmt::Formatter<'_>, node: u32) -> fmt::Result {
        let assembly = self.assembly;
        let data = &assembly.layout.schedule().staged().nodes()[node as usize];
        let at = assembly
            .positions
            .get(&data.span)
            .map_or("", String::as_str);

        match (data.op, data.seed.name) {
            (Op::Input(_) | Op::State | Op::Hint, Some(name)) => {
                f.write_str(self.interp.forest.name(name))
            }
            (Op::Prim(name), _) => write!(f, "{name} {at}"),
            _ => f.write_str(at),
        }
    }

    fn column(
        &self,
        f: &mut fmt::Formatter<'_>,
        held: Option<(u32, bool)>,
        column: u32,
    ) -> fmt::Result {
        match held {
            Some((node, false)) => self.value(f, node),
            Some((node, true)) => {
                self.value(f, node)?;
                f.write_str(" high")
            }
            None => write!(f, "column {column}"),
        }
    }

    fn word(&self, table: usize, column: u32) -> Option<(u32, bool)> {
        let assembly = self.assembly;
        let staged = assembly.layout.schedule().staged();
        let nodes = staged.tables()[table].nodes;

        range(nodes).find_map(|node| {
            let word = assembly.placed.values[node].word?;
            let wide = staged.nodes()[node].ty == Scalar::Field(Tower::B256);

            match column.checked_sub(word) {
                Some(0) => Some((node as u32, false)),
                Some(1) if wide => Some((node as u32, true)),
                _ => None,
            }
        })
    }

    fn free(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let assembly = self.assembly;
        let layout = &assembly.layout;
        let schedule = layout.schedule();
        let staged = schedule.staged();

        let mut spans = Vec::new();
        let mut forms: Vec<Form> = Vec::new();
        let mut index = HashMap::new();

        for (table, sheet) in assembly.sheets.iter().enumerate() {
            forms.clear();
            index.clear();

            for at in range(staged.tables()[table].nodes) {
                let node = &staged.nodes()[at];
                let id = at as u32;

                if node.op != Op::Hint {
                    continue;
                }

                let band = Band {
                    scope: schedule.scope(id),
                    rows: staged.guard(id),
                    from: schedule.row(id),
                    to: schedule.row(id),
                };

                spans.clear();
                sheet.grid.spans(staged, band, &mut spans);

                let count = match layout.commits(id) {
                    true => spans.len() as u64 * u64::from(sheet.grid.height.blocks),
                    false => 0,
                };

                let form = *index.entry(node.span).or_insert_with(|| {
                    forms.push(Form {
                        span: node.span,
                        counts: Vec::new(),
                    });

                    forms.len() - 1
                });

                let counts = &mut forms[form].counts;
                match counts.iter_mut().find(|(ty, _)| *ty == node.ty) {
                    Some((_, total)) => *total += count,
                    None => counts.push((node.ty, count)),
                }
            }

            for form in &forms {
                let position = assembly
                    .positions
                    .get(&form.span)
                    .map_or("", String::as_str);

                write!(f, "free {} {position}", sheet.name)?;

                for &(ty, count) in &form.counts {
                    write!(f, " {count} ")?;

                    match ty {
                        Scalar::Word(width) => f.write_str(&uint_name(width))?,
                        Scalar::Field(tower) => f.write_str(tower.name())?,
                        Scalar::Int(_) => f.write_str("integer")?,
                    }
                }

                f.write_str("\n")?;
            }
        }

        Ok(())
    }
}

impl fmt::Display for Report<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let assembly = self.assembly;
        let layout = &assembly.layout;
        let staged = layout.schedule().staged();

        for (table, sheet) in assembly.sheets.iter().enumerate() {
            let height = sheet.grid.height;

            writeln!(
                f,
                "{}: {} rows of {}, {} bytes per row",
                sheet.name,
                height.block * height.blocks,
                height.height,
                layout.bytes(table)
            )?;

            let mut virtuals = 0;
            for (expansion, holders) in layout.entries(table) {
                let count = match expansion {
                    Expansion::PassThrough { count, storage } => {
                        write!(f, "  pass-through {count} {storage:?}:")?;
                        count
                    }
                    Expansion::ExpandBits { count, storage } => {
                        write!(f, "  expand-bits {count} {storage:?}:")?;
                        count * storage.bits()
                    }
                    Expansion::ReusePassThrough { start, count } => {
                        write!(f, "  reuse-pass-through {start} {count}:")?;
                        count
                    }
                    Expansion::ControlBits { count } => {
                        write!(f, "  control-bits {count}:")?;
                        count
                    }
                };

                if let Expansion::ReusePassThrough { .. } = expansion {
                    for (at, column) in (virtuals..virtuals + count).enumerate() {
                        separate(f, at)?;
                        self.column(f, self.word(table, column), column)?;
                    }
                }

                for (at, &holder) in holders.iter().enumerate() {
                    separate(f, at)?;
                    self.holder(f, holder)?;
                }

                f.write_str("\n")?;

                virtuals += count;
            }

            let degrees = &assembly.degrees[range(sheet.degrees)];
            let degree = degrees.iter().max().copied().unwrap_or(0);

            writeln!(f, "  {} roots, degree {degree}", degrees.len())?;

            let bounds = &assembly.pins.bounds[range(sheet.bounds)];
            for (at, bound) in bounds.iter().enumerate() {
                let node = self.word(table, bound.column);

                f.write_str(if at == 0 { "  pins " } else { ", " })?;
                self.column(f, node, bound.column)?;
                write!(f, "@{} = ", bound.row)?;

                match node.map(|(node, _)| staged.nodes()[node as usize].ty) {
                    Some(Scalar::Field(_)) => write!(f, "{:#x}", bound.value)?,
                    _ => write!(f, "{}", bound.value)?,
                }
            }

            if !bounds.is_empty() {
                f.write_str("\n")?;
            }

            let slots = &assembly.pins.slots[range(sheet.slots)];
            for (slot, &(column, row)) in slots.iter().enumerate() {
                f.write_str(if slot == 0 { "  public " } else { ", " })?;
                self.column(f, self.word(table, column), column)?;
                write!(f, "@{row} -> slot {slot}")?;
            }

            if !slots.is_empty() {
                f.write_str("\n")?;
            }
        }

        self.free(f)
    }
}

fn separate(f: &mut fmt::Formatter<'_>, at: usize) -> fmt::Result {
    f.write_str(if at == 0 { " " } else { ", " })
}
