// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::borrow::Cow;

use hekate_core::errors;
use hekate_math::{Block256, TowerField};
use hekate_program::constraint::builder::{ConstraintSystem, Expr};

const UNREAD: errors::Error = errors::Error::InvariantViolation {
    message: "constraint node reads past the nodes, terms and values before it",
};

/// Constraints of one table as the arena hekate's builder
/// allocates them, each range a start and length into an array.
pub(crate) struct Constraints<'c> {
    /// Nodes in arena order, each operand an earlier node.
    pub(crate) nodes: Cow<'c, [Node]>,

    /// Operands of every sum, each sum holding one range of them.
    pub(crate) terms: Cow<'c, [u32]>,

    /// Tower coordinates of every constant and scale factor.
    pub(crate) values: Cow<'c, [[u128; 2]]>,

    /// Root nodes in constraint order, each with its label.
    pub(crate) roots: Cow<'c, [(u32, Option<&'static str>)]>,
}

/// Node of the arena, one call of hekate's builder each.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Node {
    /// Cell of this row in the virtual column.
    Col(u32),

    /// Cell of the next row in the virtual column.
    Next(u32),

    /// Constant at the index into `values`.
    Constant(u32),

    /// Sum of two nodes.
    Add(u32, u32),

    /// Product of two nodes.
    Mul(u32, u32),

    /// Constant at the index into `values` times the node.
    Scale(u32, u32),

    /// Sum of the nodes one range of `terms` holds.
    Sum(u32, u32),
}

/// Builds every node into hekate's builder in arena order,
/// then constrains each root under its label.
///
/// # Errors
/// Node reading a node, term or value past those before it.
pub(crate) fn replay<F: TowerField + From<Block256>>(
    cs: &ConstraintSystem<F>,
    constraints: &Constraints<'_>,
) -> errors::Result<()> {
    let mut built: Vec<Expr<'_, F>> = Vec::with_capacity(constraints.nodes.len());
    let mut parts = Vec::new();

    for &node in constraints.nodes.iter() {
        let expr = match node {
            Node::Col(column) => cs.col(column as usize),
            Node::Next(column) => cs.next(column as usize),
            Node::Constant(at) => cs.constant(value(constraints, at)?),
            Node::Add(x, y) => read(&built, x)? + read(&built, y)?,
            Node::Mul(x, y) => read(&built, x)? * read(&built, y)?,
            Node::Scale(at, x) => cs.scale(value(constraints, at)?, read(&built, x)?),
            Node::Sum(start, count) => {
                let start = start as usize;
                let terms = constraints
                    .terms
                    .get(start..start + count as usize)
                    .ok_or(UNREAD)?;

                parts.clear();

                for &term in terms {
                    parts.push(read(&built, term)?);
                }

                cs.sum(&parts)
            }
        };

        built.push(expr);
    }

    for &(root, label) in constraints.roots.iter() {
        let root = read(&built, root)?;
        match label {
            Some(label) => cs.constrain_named(label, root),
            None => cs.constrain(root),
        }
    }

    Ok(())
}

fn read<'a, F: TowerField>(built: &[Expr<'a, F>], at: u32) -> errors::Result<Expr<'a, F>> {
    built.get(at as usize).copied().ok_or(UNREAD)
}

fn value<F: TowerField + From<Block256>>(
    constraints: &Constraints<'_>,
    at: u32,
) -> errors::Result<F> {
    constraints
        .values
        .get(at as usize)
        .map(|&value| F::from(Block256(value)))
        .ok_or(UNREAD)
}
