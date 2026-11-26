// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hekate_math::TowerField;
use hekate_program::constraint::{ConstraintAst, ConstraintExpr, ExprId};
use hkc::eval::prim::Terms;

pub fn measure<F: TowerField>(ast: &ConstraintAst<F>) -> Vec<Terms> {
    let mut forms: Vec<Terms> = Vec::with_capacity(ast.arena.len());
    for at in 0..ast.arena.len() {
        let form = match ast.arena.get(ExprId(at as u32)) {
            ConstraintExpr::Cell(_) => Terms::CELL,
            ConstraintExpr::Const(_) => Terms::CONSTANT,
            ConstraintExpr::Add(x, y) => forms[x.0 as usize].plus(forms[y.0 as usize]),
            ConstraintExpr::Mul(x, y) => forms[x.0 as usize].times(forms[y.0 as usize]),
            ConstraintExpr::Scale(_, x) => forms[x.0 as usize],
            ConstraintExpr::Sum(parts) => parts.iter().fold(Terms::default(), |sum, part| {
                sum.plus(forms[part.0 as usize])
            }),
        };

        forms.push(form);
    }

    ast.roots
        .iter()
        .map(|root| forms[root.0 as usize])
        .collect()
}
