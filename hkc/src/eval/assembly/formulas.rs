// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::{fmt, mem};

use hekate_math::Block256;
use hekate_program::constraint::{ConstraintAst, ConstraintExpr, ExprId};

use super::files::each_operand;
use super::names::Names;

/// Terms up to which a node read more than once is written out at each read.
const SHORT: u32 = 4;

/// Part of one formula still to print.
#[derive(Clone, Copy)]
enum Step {
    /// This node, inside the list of this kind.
    Node(ExprId, Option<List>),

    /// End of the list opened last.
    Close,
}

/// List a formula nests, into which operands of its own kind merge.
#[derive(Clone, Copy, PartialEq, Eq)]
enum List {
    /// `(+ ...)`, which `Add` and `Sum` nodes print.
    Sum,

    /// `(* ...)`, which `Mul` and `Scale` nodes print.
    Product,
}

impl List {
    fn word(self) -> &'static str {
        match self {
            Self::Sum => "+",
            Self::Product => "*",
        }
    }
}

/// Constraints of one table as its file holds them, over columns by name.
pub(super) struct Formulas<'a> {
    pub(super) names: Names<'a>,

    built: ConstraintAst<Block256>,

    /// Number of each node read more than once and too long to repeat.
    numbers: Vec<Option<u32>>,

    /// Numbered nodes in the order they print,
    /// each before the first formula that reads it.
    pieces: Vec<ExprId>,

    /// Count of numbered nodes that print up to each root.
    printed: Vec<usize>,
}

impl<'a> Formulas<'a> {
    pub(super) fn new(names: Names<'a>, built: ConstraintAst<Block256>) -> Self {
        let count = built.arena.len();

        let node = |at: usize| built.arena.get(ExprId(at as u32));

        let mut uses = vec![0u32; count];
        for root in &built.roots {
            uses[root.0 as usize] += 1;
        }

        for at in 0..count {
            each_operand(node(at), |operand| uses[operand] += 1);
        }

        let mut terms = vec![0u32; count];
        let mut shared = vec![false; count];

        for at in 0..count {
            let mut own = match node(at) {
                ConstraintExpr::Cell(_) | ConstraintExpr::Const(_) | ConstraintExpr::Scale(..) => 1,
                ConstraintExpr::Add(..) | ConstraintExpr::Mul(..) | ConstraintExpr::Sum(_) => 0,
            };

            each_operand(node(at), |operand| {
                own += match shared[operand] {
                    true => 1,
                    false => terms[operand],
                }
            });

            terms[at] = own;
            shared[at] = uses[at] > 1 && own > SHORT;
        }

        let mut numbers = vec![None; count];
        let mut pieces: Vec<ExprId> = Vec::new();
        let mut printed = Vec::with_capacity(built.roots.len());
        let mut seen = vec![false; count];
        let mut rest = Vec::new();

        for root in &built.roots {
            let first = pieces.len();

            rest.push(root.0 as usize);

            while let Some(at) = rest.pop() {
                if mem::replace(&mut seen[at], true) {
                    continue;
                }

                if shared[at] {
                    pieces.push(ExprId(at as u32));
                }

                each_operand(node(at), |operand| rest.push(operand));
            }

            // The arena holds every operand before its reader
            pieces[first..].sort_unstable_by_key(|piece| piece.0);

            for (number, piece) in pieces.iter().enumerate().skip(first) {
                numbers[piece.0 as usize] = Some(number as u32);
            }

            printed.push(pieces.len());
        }

        Self {
            names,
            built,
            numbers,
            pieces,
            printed,
        }
    }

    /// Gives the numbered nodes `root` is the first to read, each with its number.
    pub(super) fn pieces(&self, root: usize) -> impl Iterator<Item = (usize, Formula<'_>)> {
        let first = root.checked_sub(1).map_or(0, |before| self.printed[before]);

        (first..self.printed[root]).map(|number| {
            let formula = Formula {
                formulas: self,
                node: self.pieces[number],
                numbered: false,
            };

            (number, formula)
        })
    }

    pub(super) fn root(&self, root: usize) -> Formula<'_> {
        Formula {
            formulas: self,
            node: self.built.roots[root],
            numbered: true,
        }
    }
}

/// One node as Heka data, the numbered nodes it reads by their numbers.
pub(super) struct Formula<'a> {
    formulas: &'a Formulas<'a>,
    node: ExprId,

    /// Whether the node itself goes by its number.
    numbered: bool,
}

impl fmt::Display for Formula<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Formulas {
            names,
            built,
            numbers,
            ..
        } = self.formulas;

        let mut steps = vec![Step::Node(self.node, None)];
        while let Some(step) = steps.pop() {
            let Step::Node(at, inside) = step else {
                f.write_str(")")?;
                continue;
            };

            let space = match inside {
                Some(_) => " ",
                None => "",
            };

            match numbers[at.0 as usize] {
                Some(number) if self.numbered || at != self.node => {
                    write!(f, "{space}${number}")?;
                    continue;
                }
                _ => {}
            }

            let expr = built.arena.get(at);
            let list = match expr {
                ConstraintExpr::Cell(cell) => {
                    let next = if cell.next_row { "'" } else { "" };
                    write!(f, "{space}{}{next}", names.column(cell.col_idx))?;

                    continue;
                }
                ConstraintExpr::Const(value) => {
                    f.write_str(space)?;
                    constant(f, value)?;

                    continue;
                }
                ConstraintExpr::Add(..) | ConstraintExpr::Sum(_) => List::Sum,
                ConstraintExpr::Mul(..) | ConstraintExpr::Scale(..) => List::Product,
            };

            if inside != Some(list) {
                write!(f, "{space}({}", list.word())?;
                steps.push(Step::Close);
            }

            if let ConstraintExpr::Scale(factor, _) = expr {
                f.write_str(" ")?;
                constant(f, factor)?;
            }

            let first = steps.len();

            each_operand(expr, |operand| {
                steps.push(Step::Node(ExprId(operand as u32), Some(list)));
            });

            steps[first..].reverse();
        }

        Ok(())
    }
}

fn constant(f: &mut fmt::Formatter<'_>, value: &Block256) -> fmt::Result {
    match value.0 {
        [low @ 0..10, 0] => write!(f, "{low}"),
        [low, 0] => write!(f, "{low:#x}"),
        [low, high] => write!(f, "[{low:#x} {high:#x}]"),
    }
}
