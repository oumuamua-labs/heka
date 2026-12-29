// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hekate_math::{Block256, TowerField};
use hekate_program::constraint::builder::{ConstraintSystem, Expr};

use super::codec::{Code, Fault, Reader, choice};
use super::field::Limbs;

/// Constraints of one table, their nodes in
/// the order hekate's builder allocates them.
#[derive(Debug, Default)]
pub struct Constraints {
    /// Tower coordinates of every constant and scale factor, each once.
    pub values: Vec<Limbs>,

    /// Nodes in arena order.
    pub nodes: Vec<Node>,

    /// Nodes that the sums add, sum after sum,
    /// each by how far back from its sum it lies.
    pub terms: Vec<u32>,

    /// Root nodes in constraint order, each with
    /// the place of its label among those of its table.
    pub roots: Vec<(u32, Option<u32>)>,
}

impl Constraints {
    /// Writes the constraints as `replay` reads them.
    pub fn write(&self, out: &mut Vec<u8>) {
        self.values.write(out);
        (self.nodes.len() as u32).write(out);

        let mut terms = self.terms.iter();
        for node in &self.nodes {
            node.write(out);

            if let Node::Sum(count) = *node {
                for term in terms.by_ref().take(count as usize) {
                    term.write(out);
                }
            }
        }

        let mut last = 0;
        let mut steps = Vec::with_capacity(self.roots.len());

        for &(root, label) in &self.roots {
            steps.push((root as i32 - last, label));

            last = root as i32;
        }

        steps.write(out);
    }
}

/// Node of the arena, one call of hekate's builder, which
/// names each node it reads by how far back that one lies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Node {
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

    /// Sum of this many nodes of `terms`.
    Sum(u32),
}

choice!(Node {
    0 => Col(column),
    1 => Next(column),
    2 => Constant(at),
    3 => Add(x, y),
    4 => Mul(x, y),
    5 => Scale(at, x),
    6 => Sum(count),
});

/// Builds the constraints `from` holds into hekate's builder, node
/// by node in arena order, each root under its label among `labels`.
///
/// # Errors
/// Bytes other than constraints, or constraint reading
/// past the nodes or values before it, or past `labels`.
pub fn replay<F: TowerField + From<Block256>>(
    cs: &ConstraintSystem<F>,
    from: &mut Reader<'_>,
    labels: &[&'static str],
) -> Result<(), Fault> {
    let values: Vec<F> = Vec::<Limbs>::read(from)?
        .into_iter()
        .map(|value| F::from(Block256(value)))
        .collect();

    let count = from.count()?;

    let mut built: Vec<Expr<'_, F>> = Vec::with_capacity(count);
    let mut parts = Vec::new();

    for _ in 0..count {
        let expr = match Node::read(from)? {
            Node::Col(column) => cs.col(column as usize),
            Node::Next(column) => cs.next(column as usize),
            Node::Constant(at) => cs.constant(value(&values, at)?),
            Node::Add(x, y) => back(&built, x)? + back(&built, y)?,
            Node::Mul(x, y) => back(&built, x)? * back(&built, y)?,
            Node::Scale(at, x) => cs.scale(value(&values, at)?, back(&built, x)?),
            Node::Sum(count) => {
                parts.clear();

                for _ in 0..count {
                    parts.push(back(&built, u32::read(from)?)?);
                }

                cs.sum(&parts)
            }
        };

        built.push(expr);
    }

    let mut root = 0u32;
    for (step, label) in Vec::<(i32, Option<u32>)>::read(from)? {
        root = root.wrapping_add_signed(step);

        let expr = built.get(root as usize).copied().ok_or(Fault::Unread)?;
        match label {
            Some(label) => {
                let label = labels.get(label as usize).ok_or(Fault::Unread)?;
                cs.constrain_named(label, expr);
            }
            None => cs.constrain(expr),
        }
    }

    Ok(())
}

fn back<'a, F: TowerField>(built: &[Expr<'a, F>], by: u32) -> Result<Expr<'a, F>, Fault> {
    built
        .len()
        .checked_sub(by as usize)
        .and_then(|at| built.get(at))
        .copied()
        .ok_or(Fault::Unread)
}

fn value<F: TowerField>(values: &[F], at: u32) -> Result<F, Fault> {
    values.get(at as usize).copied().ok_or(Fault::Unread)
}

#[cfg(test)]
mod tests {
    use hekate_program::constraint::{ConstraintAst, ExprId};

    use super::super::codec::file;
    use super::*;

    const LABELS: [&str; 2] = ["scaled", "summed"];

    fn sample() -> Constraints {
        Constraints {
            values: vec![[7, 0], [9, u128::MAX]],
            nodes: vec![
                Node::Col(3),
                Node::Next(3),
                Node::Constant(0),
                Node::Add(3, 2),
                Node::Mul(1, 2),
                Node::Scale(1, 1),
                Node::Sum(3),
            ],
            terms: vec![6, 5, 1],
            roots: vec![(6, Some(1)), (3, None), (5, Some(0))],
        }
    }

    fn replayed(constraints: &Constraints) -> Result<ConstraintAst<Block256>, Fault> {
        let mut bytes = Vec::new();
        constraints.write(&mut bytes);

        let file = file(&bytes, &[]);
        let [mut from, _] = Reader::open(&file)?;
        let cs = ConstraintSystem::new();

        replay(&cs, &mut from, &LABELS)?;
        from.end()?;

        Ok(cs.build())
    }

    fn nodes(ast: &ConstraintAst<Block256>) -> Vec<String> {
        (0..ast.arena.len() as u32)
            .map(|at| format!("{:?}", ast.arena.get(ExprId(at))))
            .collect()
    }

    #[test]
    fn replay_builds_what_was_written() {
        let cs = ConstraintSystem::<Block256>::new();
        let (now, next) = (cs.col(3), cs.next(3));
        let seven = cs.constant(Block256([7, 0]));
        let added = now + next;
        let product = added * seven;
        let scaled = cs.scale(Block256([9, u128::MAX]), product);

        cs.constrain_named("summed", cs.sum(&[now, next, scaled]));
        cs.constrain(added);
        cs.constrain_named("scaled", scaled);

        let direct = cs.build();
        let read = replayed(&sample()).unwrap();

        assert_eq!(nodes(&read), nodes(&direct));
        assert_eq!(read.roots, direct.roots);
        assert_eq!(read.labels, direct.labels);
    }

    #[test]
    fn reads_past_what_is_built_are_refused() {
        let node = |at: usize, node| {
            let mut constraints = sample();
            constraints.nodes[at] = node;

            constraints
        };

        let term = |by| Constraints {
            terms: vec![6, by, 1],
            ..sample()
        };

        let root = |root| Constraints {
            roots: vec![(3, None), root],
            ..sample()
        };

        for (at, constraints) in [
            node(2, Node::Constant(2)),
            node(3, Node::Add(4, 2)),
            node(3, Node::Add(3, 0)),
            node(4, Node::Mul(5, 2)),
            node(4, Node::Mul(1, 0)),
            node(5, Node::Scale(2, 1)),
            node(5, Node::Scale(1, 0)),
            term(7),
            term(0),
            root((7, None)),
            root((6, Some(2))),
        ]
        .iter()
        .enumerate()
        {
            assert_eq!(replayed(constraints).err(), Some(Fault::Unread), "{at}");
        }
    }
}
