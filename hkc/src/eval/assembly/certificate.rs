// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::{array, fmt};

use heka_rt::plan::Columns;
use heka_rt::shape::range;

use crate::eval::layout::{Gate, Lives, Role};

use super::{Assembly, Demand, Kind, tower};

/// One assembly's certificate as Heka data: where each staged
/// table sits in the program, its schedule, the columns each
/// value takes and the demand each group of roots serves.
pub struct Certificate<'a> {
    pub(super) assembly: &'a Assembly,
}

impl fmt::Display for Certificate<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let assembly = self.assembly;

        f.write_str("[:version 1]\n")?;

        for (table, seat) in seats(assembly).into_iter().enumerate() {
            let height = assembly.sheets[table].grid.height;
            let (block, blocks, rows) = (height.block, height.blocks, height.height);

            match seat {
                Seat::Unplaced => writeln!(f, "[:table {table} nil]")?,
                Seat::Native { at, count } => {
                    writeln!(f, "[:native {table} {at} {count} {block} {blocks} {rows}]")?
                }
                Seat::Placed { at, offsets } => {
                    let [columns, roots, fixed, bounds, endpoints] = offsets;

                    writeln!(
                        f,
                        "[:table {table} {at} [{columns} {roots} {fixed} {bounds} {endpoints}] \
                         {block} {blocks} {rows}]"
                    )?;

                    schedule(f, assembly, table)?;
                    placement(f, assembly, table)?;
                    provenance(f, assembly, table)?;
                    binds(f, assembly, table)?;
                }
            }
        }

        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Seat {
    Unplaced,
    Native { at: usize, count: usize },
    Placed { at: usize, offsets: [u32; 5] },
}

/// Seats every table where `build` places it: the main
/// table first, each table attached at its chiplet, and
/// each table `mount` merges after all its host held.
fn seats(assembly: &Assembly) -> Vec<Seat> {
    let staged = assembly.staged();

    let mut seats = vec![Seat::Unplaced; assembly.sheets.len()];
    seat(assembly, 0, 0, [0; 5], &mut seats);

    let mut next = 1;
    for (table, count) in assembly.chiplets() {
        match staged.tables()[table].native {
            Some(_) => seats[table] = Seat::Native { at: next, count },
            None => {
                seat(assembly, table, next, [0; 5], &mut seats);
            }
        }

        next += count;
    }

    seats
}

fn seat(
    assembly: &Assembly,
    table: usize,
    at: usize,
    offsets: [u32; 5],
    seats: &mut [Seat],
) -> [u32; 5] {
    let sheet = &assembly.sheets[table];
    let own = [
        assembly.layout.virtuals(table),
        sheet.degrees.1,
        sheet.pins.1,
        sheet.bounds.1 + sheet.slots.1,
        sheet.buses.1,
    ];

    seats[table] = Seat::Placed { at, offsets };

    let mut next = array::from_fn(|k| offsets[k] + own[k]);
    for mounted in assembly.mounted(table) {
        next = seat(assembly, mounted, at, next, seats);
    }

    next
}

fn schedule(f: &mut fmt::Formatter<'_>, assembly: &Assembly, table: usize) -> fmt::Result {
    let schedule = assembly.layout.schedule();
    let data = &schedule.staged().tables()[table];

    for looped in range(data.loops).map(|at| at as u32) {
        let (start, block) = (schedule.start(looped), schedule.block(looped));
        let rows = schedule.run_rows(looped);

        writeln!(f, "[:loop {looped} {start} {block} {rows}]")?;
    }

    for call in range(data.calls).map(|at| at as u32) {
        let (row, (first, count)) = (schedule.call_row(call), schedule.ranks(call));
        writeln!(f, "[:call {call} {row} {first} {count}]")?;
    }

    let rows = range(data.nodes).map(|at| {
        let node = at as u32;

        assembly
            .placed
            .streamed(node)
            .map_or_else(|| schedule.row(node), |held| held.row)
    });

    f.write_str("[:rows ")?;
    numbers(f, rows)?;
    f.write_str("]\n")
}

fn placement(f: &mut fmt::Formatter<'_>, assembly: &Assembly, table: usize) -> fmt::Result {
    let Assembly {
        layout,
        sheets,
        placed,
        ..
    } = assembly;

    let staged = layout.schedule().staged();
    let data = &staged.tables()[table];
    let sheet = &sheets[table];

    for node in range(data.nodes) {
        place(f, "face", node, placed.values[node])?;
    }

    for at in range(data.nodes).map(|node| node as u32) {
        if !layout.commits(at) {
            let need = layout.need(at);
            let faces = match (need.word, need.bits) {
                (true, true) => ":both",
                (true, false) => ":word",
                (false, true) => ":bits",
                (false, false) => ":none",
            };

            writeln!(f, "[:need {at} {faces}]")?;
        }
    }

    for node in range(data.nodes) {
        let cells = placed.cells[node];
        let columns = Columns {
            word: cells.field,
            bits: cells.bits,
        };

        place(f, "cells", node, columns)?;
    }

    let loops = range(data.loops);

    let owned = || {
        let loops = loops.clone();

        staged
            .columns()
            .iter()
            .enumerate()
            .filter(move |(_, held)| loops.contains(&(held.owner as usize)))
    };

    for (at, _) in owned() {
        place(f, "column", at, placed.fixed[at])?;
    }

    for (at, held) in owned() {
        let (first, count) = placed.hot[at];

        if count > 0 {
            write!(f, "[:hot {at} {first} [")?;

            for (k, &raw) in layout.one_hot(at as u32).iter().enumerate() {
                if k > 0 {
                    f.write_str(" ")?;
                }

                let [low, high] = tower(held.ty, raw);
                write!(f, "[{low} {high}]")?;
            }

            f.write_str("]]\n")?;
        }
    }

    let (offsets, spans) = layout.clocks();

    for looped in loops {
        let (first, count) = placed.clocks[looped];

        if count > 0 {
            write!(f, "[:clock {looped} {first} ")?;
            numbers(f, offsets[range(spans[looped])].iter())?;
            f.write_str("]\n")?;
        }
    }

    for selector in range(layout.selection().tables[table]) {
        writeln!(f, "[:gate {selector} {}]", placed.gates[selector])?;
    }

    for &(first, count) in &placed.tails[range(sheet.tails)] {
        writeln!(f, "[:tail {first} {count}]")?;
    }

    for &(first, count) in &placed.zeros[range(sheet.zeros)] {
        writeln!(f, "[:zero {first} {count}]")?;
    }

    Ok(())
}

fn provenance(f: &mut fmt::Formatter<'_>, assembly: &Assembly, table: usize) -> fmt::Result {
    let sheet = &assembly.sheets[table];
    for group in &assembly.written[range(sheet.written)] {
        let count = group.roots.1;

        if count == 0 {
            continue;
        }

        write!(f, "[:roots :{} ", group.kind.keyword())?;
        demand(f, group.demand)?;
        f.write_str(" ")?;

        match group.kind {
            Kind::Pin(lives) => live(f, lives)?,
            _ => gate(f, group.gate)?,
        }

        writeln!(f, " {count}]")?;
    }

    Ok(())
}

fn binds(f: &mut fmt::Formatter<'_>, assembly: &Assembly, table: usize) -> fmt::Result {
    let binds = &assembly.layout.selection().binds;
    for bind in binds.iter().filter(|bind| bind.table as usize == table) {
        let role = match bind.role {
            Role::Holder => "holder",
            Role::Follower => "follower",
        };

        writeln!(
            f,
            "[:bind {} :{role} {} {} {}]",
            bind.node, bind.first, bind.step, bind.count
        )?;
    }

    Ok(())
}

fn demand(f: &mut fmt::Formatter<'_>, demand: Demand) -> fmt::Result {
    match demand {
        Demand::Node(node) => write!(f, "(node {node})"),
        Demand::Step { state, path } => write!(f, "(step {state} {path})"),
        Demand::Start(state) => write!(f, "(start {state})"),
        Demand::Effect(effect) => write!(f, "(effect {effect})"),
        Demand::Port { call, at } => write!(f, "(port {call} {at})"),
        Demand::Element { stream, element } => write!(f, "(element {stream} {element})"),
        Demand::Tail(tail) => write!(f, "(tail {tail})"),
    }
}

fn gate(f: &mut fmt::Formatter<'_>, gate: Gate) -> fmt::Result {
    match gate {
        Gate::Always => f.write_str(":always"),
        Gate::Never => f.write_str(":never"),
        Gate::Bit(selector) => write!(f, "(bit {selector})"),
    }
}

fn live(f: &mut fmt::Formatter<'_>, lives: Lives) -> fmt::Result {
    match lives {
        Lives::Gate(on) => gate(f, on),
        Lives::Either {
            first,
            second,
            disjoint: false,
        } => write!(f, "(either {first} {second})"),
        Lives::Either {
            first,
            second,
            disjoint: true,
        } => write!(f, "(disjoint {first} {second})"),
    }
}

fn place(f: &mut fmt::Formatter<'_>, tag: &str, at: usize, columns: Columns) -> fmt::Result {
    let (first, count) = columns.bits;
    match columns.word {
        Some(word) => writeln!(f, "[:{tag} {at} {word} {first} {count}]"),
        None if count > 0 => writeln!(f, "[:{tag} {at} nil {first} {count}]"),
        None => Ok(()),
    }
}

fn numbers<T: fmt::Display>(
    f: &mut fmt::Formatter<'_>,
    values: impl Iterator<Item = T>,
) -> fmt::Result {
    f.write_str("[")?;

    for (at, value) in values.enumerate() {
        if at > 0 {
            f.write_str(" ")?;
        }

        write!(f, "{value}")?;
    }

    f.write_str("]")
}
