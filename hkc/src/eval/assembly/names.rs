// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::collections::HashMap;
use std::fmt;

use heka_rt::kernel::{Cell, Kernel};
use heka_rt::plan::Columns;
use heka_rt::shape::range;

use crate::eval::Interpreter;
use crate::eval::term::Op;
use crate::source::Span;

use super::Assembly;

/// Characters that printed names give a meaning of their own. A value whose
/// name holds one takes a number, which keeps a table's names distinct.
const MARKS: [char; 4] = ['.', ':', '\'', '$'];

/// Value, gate, clock or other thing that takes columns of one table.
struct Taker<'a> {
    kind: &'static str,
    word: &'a str,
    name: String,
    origin: Option<(&'static str, u32)>,
    place: Option<&'a str>,
    parts: Vec<Part>,
}

/// Run of columns that holds one face of its taker.
#[derive(Clone, Copy)]
struct Part {
    face: Face,
    first: u32,
    count: u32,
}

impl Part {
    fn name(self, taker: &str, at: u32) -> String {
        match (self.face, self.count, at) {
            (Face::Word, 1, _) => taker.to_owned(),
            (Face::Word, _, 0) => format!("{taker}:lo"),
            (Face::Word, ..) => format!("{taker}:hi"),
            (Face::Bits, ..) => format!("{taker}:{at}"),
            (Face::Cell, 1, _) => format!("{taker}:cell"),
            (Face::Cell, _, 0) => format!("{taker}:cell-lo"),
            (Face::Cell, ..) => format!("{taker}:cell-hi"),
            (Face::Cells, ..) => format!("{taker}:c{at}"),
            (Face::Hot, ..) => format!("{taker}:h{at}"),
        }
    }
}

/// What one run of columns holds of its taker.
#[derive(Clone, Copy)]
enum Face {
    /// Whole value, in two halves for `gf256`.
    Word,

    /// Bits of the value, lowest first.
    Bits,

    /// Field element its entry commits, in two halves for `gf256`.
    Cell,

    /// Bits its entry commits, such as carries.
    Cells,

    /// One bit per distinct nonzero value of
    /// a fixed column, one on the rows that hold it.
    Hot,
}

impl Face {
    fn word(self) -> &'static str {
        match self {
            Self::Word => "word",
            Self::Bits => "bits",
            Self::Cell => "cell",
            Self::Cells => "cells",
            Self::Hot => "hot",
        }
    }
}

/// Names of the virtual columns of one table, each made of
/// what the column holds and the part of it that stands there.
pub(super) struct Names<'a> {
    columns: Vec<String>,
    takers: Vec<Taker<'a>>,
}

impl<'a> Names<'a> {
    pub(super) fn new(assembly: &'a Assembly, interp: &'a Interpreter, table: usize) -> Self {
        let mut takers = takers(assembly, interp, table);
        let mut alike: HashMap<&str, u32> = HashMap::new();

        for taker in &takers {
            *alike.entry(taker.word).or_default() += 1;
        }

        let width = assembly.layout.virtuals(table);

        let mut columns: Vec<String> = (0..width).map(|at| format!(".{at}")).collect();
        let mut numbers: HashMap<&str, u32> = HashMap::new();

        for taker in &mut takers {
            let number = numbers.entry(taker.word).or_default();
            let clear = !matches!(taker.word, "+" | "*") && !taker.word.contains(MARKS);

            taker.name = match clear && alike[taker.word] == 1 {
                true => taker.word.to_owned(),
                false => format!("{}.{number}", taker.word),
            };

            *number += 1;

            for part in &taker.parts {
                for at in 0..part.count {
                    columns[(part.first + at) as usize] = part.name(&taker.name, at);
                }
            }
        }

        Self { columns, takers }
    }

    pub(super) fn column(&self, at: usize) -> &str {
        &self.columns[at]
    }
}

impl fmt::Display for Names<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for taker in &self.takers {
            write!(f, "[:{} {}", taker.kind, taker.name)?;

            if let Some((word, index)) = taker.origin {
                write!(f, " ({word} {index})")?;
            }

            if let Some(place) = taker.place {
                write!(f, " {place:?}")?;
            }

            for part in &taker.parts {
                write!(f, " ({} {} {})", part.face.word(), part.first, part.count)?;
            }

            f.write_str("]\n")?;
        }

        Ok(())
    }
}

fn takers<'a>(assembly: &'a Assembly, interp: &'a Interpreter, table: usize) -> Vec<Taker<'a>> {
    let Assembly {
        layout,
        placed,
        sheets,
        ..
    } = assembly;

    let staged = layout.schedule().staged();
    let selection = layout.selection();
    let data = &staged.tables()[table];
    let sheet = &sheets[table];

    let mut takers = Vec::new();

    let mut take = |kind, word, origin, span: Option<Span>, parts: Vec<Part>| {
        if !parts.is_empty() {
            takers.push(Taker {
                kind,
                word,
                name: String::new(),
                origin,
                place: span.map(|span| assembly.position(span)),
                parts,
            });
        }
    };

    for at in range(data.nodes) {
        let node = &staged.nodes()[at];
        let cells = placed.cells[at];

        let mut parts = faces(placed.values[at], node.ty.limbs());

        if let Some(first) = cells.field {
            let entry = layout.entry(at as u32);
            parts.push(Part {
                face: Face::Cell,
                first,
                count: entry.map_or(1, |entry| halves(entry.kernel())),
            });
        }

        if let (first, count @ 1..) = cells.bits {
            parts.push(Part {
                face: Face::Cells,
                first,
                count,
            });
        }

        let at = at as u32;
        let word = source_word(assembly, interp, at);

        take("value", word, Some(("node", at)), Some(node.span), parts);
    }

    let loops = range(data.loops);
    for (at, column) in staged.columns().iter().enumerate() {
        let owner = column.owner as usize;
        if !loops.contains(&owner) {
            continue;
        }

        let mut parts = faces(placed.fixed[at], column.ty.limbs());

        if let ((first, count @ 1..), false) = (placed.hot[at], layout.rides(at as u32)) {
            parts.push(Part {
                face: Face::Hot,
                first,
                count,
            });
        }

        let origin = Some(("column", at as u32));
        let span = Some(staged.loops()[owner].span);

        take("fixed", "fixed", origin, span, parts);
    }

    for looped in loops {
        let origin = Some(("loop", looped as u32));
        let span = Some(staged.loops()[looped].span);

        take("clock", "clock", origin, span, run(placed.clocks[looped]));
    }

    for selector in range(selection.tables[table]) {
        let origin = Some(("selector", selector as u32));
        take(
            "gate",
            "gate",
            origin,
            None,
            run((placed.gates[selector], 1)),
        );
    }

    for (link, &column) in selection.links.iter().zip(&placed.links) {
        if link.table as usize == table {
            take("link", "link", None, None, run((column, 1)));
        }
    }

    for &tail in &placed.tails[range(sheet.tails)] {
        take("tail", "tail", None, None, run(tail));
    }

    for &zero in &placed.zeros[range(sheet.zeros)] {
        take("zero", "zero", None, None, run(zero));
    }

    takers
}

fn source_word<'a>(assembly: &'a Assembly, interp: &'a Interpreter, node: u32) -> &'a str {
    let staged = assembly.staged();
    let data = &staged.nodes()[node as usize];
    let names = &interp.forest;

    match (data.op, data.seed.name) {
        (Op::Input(_) | Op::State | Op::Hint, Some(name)) => names.name(name),
        (Op::Prim("/"), _) => "div",
        (Op::Prim(name), _) => name,
        (Op::Returned(call), _) => {
            let callee = staged.calls()[call as usize].table;
            let var = staged.tables()[callee as usize].var;

            names.name(interp.var(var).name)
        }
        (Op::Select, _) => "if",
        (Op::Stream | Op::Gather, _) => "nth",
        (Op::Commit, _) => "commit",
        _ => "value",
    }
}

fn faces(columns: Columns, limbs: u32) -> Vec<Part> {
    let Some(first) = columns.word else {
        return run(columns.bits);
    };

    let mut parts = vec![Part {
        face: Face::Word,
        first,
        count: limbs,
    }];

    if let (first, count @ 1..) = columns.bits {
        parts.push(Part {
            face: Face::Bits,
            first,
            count,
        });
    }

    parts
}

fn run((first, count): (u32, u32)) -> Vec<Part> {
    let face = match count {
        0 => return Vec::new(),
        1 => Face::Word,
        _ => Face::Bits,
    };

    vec![Part { face, first, count }]
}

fn halves(kernel: Kernel) -> u32 {
    kernel
        .cells()
        .find_map(|cell| match cell {
            Cell::Field(tower) => Some(tower.limbs()),
            Cell::Bits(_) => None,
        })
        .unwrap_or(1)
}
