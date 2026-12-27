// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod forge;
mod terms;

use std::collections::BTreeSet;

use forge::{coordinates, division, scaled};
use heka_rt::divide;
use heka_rt::field::Tower;
use heka_rt::fill;
use heka_rt::kernel::{Cell, Index, Kernel, Lowering, Operand};
use hekate_core::errors;
use hekate_core::trace::{ColumnType, TraceBuilder};
use hekate_math::{
    Bit, Block8, Block16, Block32, Block64, Block128, Block256, Flat, HardwareField, TowerField,
};
use hekate_program::circuit::Circuit;
use hekate_program::constraint::builder::{ConstraintSystem, Expr};
use hekate_program::constraint::{ConstraintAst, ConstraintExpr, ExprId};
use hekate_program::{ProgramInstance, ProgramWitness};
use hekate_scribble::{MutationKind, ScribbleConfig, assert_all_caught};
use hkc::eval::prim::{
    Backend, Build, Entry, Faces, Gating, Input, Need, Out, Refusal, Roots, Schoolbook, TermCount,
    Terms, entry,
};
use hkc::eval::term::{Op, Scalar};
use hkc::eval::{Interpreter, Limits};
use hkc::source::{FileId, SourceMap};
use terms::measure;

type F = Block256;

const DRAWS: usize = 6;

const WIDTHS: [u8; 9] = [1, 2, 7, 8, 31, 32, 33, 63, 64];

const TOWERS: [Tower; 6] = [
    Tower::B8,
    Tower::B16,
    Tower::B32,
    Tower::B64,
    Tower::B128,
    Tower::B256,
];

const CELL_MUTATIONS: [MutationKind; 6] = [
    MutationKind::BitFlip,
    MutationKind::OutOfBounds,
    MutationKind::FlipSelector,
    MutationKind::ColumnUniformWrite,
    MutationKind::RowSegmentZero,
    MutationKind::MonotonicReplace,
];

const WORD_BINARY: [&str; 22] = [
    "+%", "+", "-%", "-", "*", "*%", "<", ">", "<=", ">=", "max", "min", "=", "and", "or", "xor",
    "bit-and", "bit-or", "bit-xor", "quot", "rem", "mod",
];

const FIELD_BINARY: [&str; 10] = ["+", "-", "+%", "-%", "xor", "bit-xor", "*", "*%", "/", "="];

const AMOUNTS: [&str; 6] = [
    "shl",
    "shr",
    "bit-shift-left",
    "bit-shift-right",
    "rotl",
    "rotr",
];

const COVERED: &str = "(defcircuit c [^:secret ^u32 x ^:secret ^u32 y ^:secret ^gf64 f \
                       ^:secret ^gf64 g ^:secret ^bit p ^:secret ^bit q]\n\
                       (publish [(+% x y) (+ x y) (inc x) (-% x y) (- x y) (dec x) (-% x) (- x)\n\
                       (* x y) (*% x y) (< x y) (> x y) (<= x y) (>= x y) (max x y) (min x y)\n\
                       (= x y) (not= x y) (and p q) (or p q) (xor p q) (not p) (bit-and x y)\n\
                       (bit-or x y) (bit-xor x y) (xor x y) (not x) (shl x 3) (shr x 3)\n\
                       (bit-shift-left x 3) (bit-shift-right x 3) (rotl x 3) (rotr x 3) (bit x 3)\n\
                       (slice x 3 9) (as u64 x) (as gf64 p) (if p x y) (+ f g) (- f g) (+% f g)\n\
                       (xor f g) (* f g) (*% f g) (/ f g) (inv f) (= f g) (as gf128 f) (bit f 3)\n\
                       (slice f 0 8) (inc f) (dec f) (* f p) (+ p f) (= f p) (/ f p)\n\
                       (if q f p) (quot x y) (rem x y) (mod x y) (sqrt f)\n\
                       (quot x 8) (rem x 10) (mod x (as u32 6))]))";

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);

        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);

        z ^ (z >> 31)
    }

    fn value(&mut self, width: u32) -> [u128; 2] {
        let low = self.limb(width.min(128));
        match width {
            129.. => [low, self.limb(width - 128)],
            _ => [low, 0],
        }
    }

    fn limb(&mut self, width: u32) -> u128 {
        let wide = (u128::from(self.next()) << 64) | u128::from(self.next());
        match self.next() % 8 {
            0 => 0,
            1 => mask(width),
            2 => 1 & mask(width),
            _ => wide & mask(width),
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Draw {
    value: [u128; 2],
    width: u16,
    constant: bool,
}

struct Case {
    entry: Entry,
    operands: Vec<Scalar>,
    result: Scalar,
    draws: Vec<Draw>,
    expected: Option<[u128; 2]>,
}

struct Session {
    interp: Interpreter,
    sources: SourceMap,
    files: usize,
}

impl Session {
    fn new() -> Self {
        Self {
            interp: Interpreter::new(Limits::default()).unwrap(),
            sources: SourceMap::default(),
            files: 0,
        }
    }

    fn eval(&mut self, text: &str) -> Option<[u128; 2]> {
        let file = self.source(text);

        let Ok(value) = self.interp.load(&self.sources, file) else {
            let (_, operands) = text[1..text.len() - 1].split_once(' ').unwrap();
            let file = self.source(&format!("[{operands}]"));

            assert!(self.interp.load(&self.sources, file).is_ok(), "{text}");

            return None;
        };

        let printed = self.interp.print(&value).unwrap();

        Some(parse(&printed))
    }

    fn source(&mut self, text: &str) -> FileId {
        self.files += 1;

        let name = format!("case{}.hk", self.files);

        self.sources.load(&name, text.as_bytes().to_vec()).unwrap()
    }

    fn binary(&mut self, name: &'static str, ty: Scalar, x: [u128; 2], y: [u128; 2]) -> Case {
        let result = match name {
            "<" | ">" | "<=" | ">=" | "=" => Scalar::Word(1),
            _ => ty,
        };

        Case {
            entry: lookup(Op::Prim(name), result, &[Input::Term(ty), Input::Term(ty)]),
            operands: vec![ty, ty],
            result,
            draws: vec![term(ty, x), term(ty, y)],
            expected: self.eval(&format!("({name} {} {})", literal(ty, x), literal(ty, y))),
        }
    }

    fn constant(&mut self, name: &'static str, ty: Scalar, x: [u128; 2], c: [u128; 2]) -> Case {
        let (input, c, text) = match name {
            "inc" | "dec" => (
                Input::Int(1),
                [1, 0],
                format!("({name} {})", literal(ty, x)),
            ),
            _ => (
                Input::Constant(ty, c),
                c,
                format!("({name} {} {})", literal(ty, x), literal(ty, c)),
            ),
        };

        let result = match name {
            "<" => Scalar::Word(1),
            _ => ty,
        };

        let constant = Draw {
            value: c,
            width: width(ty),
            constant: true,
        };

        let entry = lookup(Op::Prim(name), result, &[Input::Term(ty), input]);

        let mut operands = vec![ty, ty];
        let mut draws = vec![term(ty, x), constant];

        operands.truncate(entry.operands());
        draws.truncate(entry.operands());

        Case {
            entry,
            operands,
            result,
            draws,
            expected: self.eval(&text),
        }
    }

    fn unary(&mut self, name: &'static str, ty: Scalar, x: [u128; 2]) -> Case {
        Case {
            entry: lookup(Op::Prim(name), ty, &[Input::Term(ty)]),
            operands: vec![ty],
            result: ty,
            draws: vec![term(ty, x)],
            expected: self.eval(&format!("({name} {})", literal(ty, x))),
        }
    }

    fn amount(&mut self, name: &'static str, ty: Scalar, x: [u128; 2], by: u128) -> Case {
        Case {
            entry: lookup(Op::Prim(name), ty, &[Input::Term(ty), Input::Int(by)]),
            operands: vec![ty],
            result: ty,
            draws: vec![term(ty, x)],
            expected: self.eval(&format!("({name} {} {by})", literal(ty, x))),
        }
    }

    fn bit(&mut self, ty: Scalar, x: [u128; 2], at: u128) -> Case {
        let result = Scalar::Word(1);

        Case {
            entry: lookup(Op::Prim("bit"), result, &[Input::Term(ty), Input::Int(at)]),
            operands: vec![ty],
            result,
            draws: vec![term(ty, x)],
            expected: self.eval(&format!("(bit {} {at})", literal(ty, x))),
        }
    }

    fn slice(
        &mut self,
        pieces: &[(Scalar, [u128; 2])],
        from: u128,
        to: u128,
        result: Scalar,
    ) -> Case {
        let leaves: Vec<String> = pieces.iter().map(|&(ty, x)| literal(ty, x)).collect();

        let whole = match leaves.as_slice() {
            [leaf] => leaf.clone(),
            _ => format!("[{}]", leaves.join(" ")),
        };

        let text = match result {
            Scalar::Field(_) => format!("(as {} {whole})", type_text(result)),
            _ => format!("(slice {whole} {from} {to})"),
        };

        let mut inputs: Vec<Input> = pieces.iter().map(|&(ty, _)| Input::Term(ty)).collect();
        inputs.extend([Input::Int(from), Input::Int(to)]);

        Case {
            entry: lookup(Op::Prim("slice"), result, &inputs),
            operands: pieces.iter().map(|&(ty, _)| ty).collect(),
            result,
            draws: pieces.iter().map(|&(ty, x)| term(ty, x)).collect(),
            expected: self.eval(&text),
        }
    }

    fn widen(&mut self, from: Scalar, to: Scalar, x: [u128; 2]) -> Case {
        Case {
            entry: lookup(Op::Prim("as"), to, &[Input::Term(from)]),
            operands: vec![from],
            result: to,
            draws: vec![term(from, x)],
            expected: self.eval(&format!("(as {} {})", type_text(to), literal(from, x))),
        }
    }

    fn select(&mut self, ty: Scalar, c: [u128; 2], x: [u128; 2], y: [u128; 2]) -> Case {
        let bit = Scalar::Word(1);
        let inputs = [Input::Term(bit), Input::Term(ty), Input::Term(ty)];

        let text = format!(
            "(if {} {} {})",
            literal(bit, c),
            literal(ty, x),
            literal(ty, y)
        );

        Case {
            entry: lookup(Op::Select, ty, &inputs),
            operands: vec![bit, ty, ty],
            result: ty,
            draws: vec![term(bit, c), term(ty, x), term(ty, y)],
            expected: self.eval(&text),
        }
    }

    fn int_arm(&mut self, ty: Scalar, c: [u128; 2], x: [u128; 2], k: [u128; 2]) -> Case {
        let bit = Scalar::Word(1);
        let inputs = [Input::Term(bit), Input::Term(ty), Input::Int(k[0])];
        let text = format!("(if {} {} {})", literal(bit, c), literal(ty, x), k[0]);

        let constant = Draw {
            value: k,
            width: width(ty),
            constant: true,
        };

        Case {
            entry: lookup(Op::Select, ty, &inputs),
            operands: vec![bit, ty, ty],
            result: ty,
            draws: vec![term(bit, c), term(ty, x), constant],
            expected: self.eval(&text),
        }
    }

    fn mixed(
        &mut self,
        name: &'static str,
        ty: Scalar,
        x: (Scalar, [u128; 2]),
        y: (Scalar, [u128; 2]),
    ) -> Case {
        let result = match name {
            "=" => Scalar::Word(1),
            _ => ty,
        };

        let text = format!("({name} {} {})", literal(x.0, x.1), literal(y.0, y.1));

        Case {
            entry: lookup(
                Op::Prim(name),
                result,
                &[Input::Term(x.0), Input::Term(y.0)],
            ),
            operands: vec![x.0, y.0],
            result,
            draws: vec![term(x.0, x.1), term(y.0, y.1)],
            expected: self.eval(&text),
        }
    }

    fn arms(
        &mut self,
        ty: Scalar,
        c: [u128; 2],
        x: (Scalar, [u128; 2]),
        y: (Scalar, [u128; 2]),
    ) -> Case {
        let bit = Scalar::Word(1);
        let inputs = [Input::Term(bit), Input::Term(x.0), Input::Term(y.0)];

        let text = format!(
            "(if {} {} {})",
            literal(bit, c),
            literal(x.0, x.1),
            literal(y.0, y.1)
        );

        Case {
            entry: lookup(Op::Select, ty, &inputs),
            operands: vec![bit, x.0, y.0],
            result: ty,
            draws: vec![term(bit, c), term(x.0, x.1), term(y.0, y.1)],
            expected: self.eval(&text),
        }
    }
}

struct Quiet<'a>(Build<'a, F>);

impl<'a> Backend for Quiet<'a> {
    type Expr = Expr<'a, F>;

    fn constant(&mut self, coordinates: [u128; 2]) -> Self::Expr {
        self.0.constant(coordinates)
    }

    fn add(&mut self, x: Self::Expr, y: Self::Expr) -> Self::Expr {
        self.0.add(x, y)
    }

    fn mul(&mut self, x: Self::Expr, y: Self::Expr) -> Self::Expr {
        self.0.mul(x, y)
    }

    fn scale(&mut self, coordinates: [u128; 2], x: Self::Expr) -> Self::Expr {
        self.0.scale(coordinates, x)
    }

    fn sum(&mut self, terms: &[Self::Expr]) -> Self::Expr {
        self.0.sum(terms)
    }

    fn carry_out(&mut self, x: Self::Expr, y: Self::Expr, carry: Option<Self::Expr>) -> Self::Expr {
        self.0.carry_out(x, y, carry)
    }

    fn borrow_out(
        &mut self,
        x: Self::Expr,
        y: Self::Expr,
        borrow: Option<Self::Expr>,
    ) -> Self::Expr {
        self.0.borrow_out(x, y, borrow)
    }

    fn schoolbook_mul(
        &mut self,
        _: &[Self::Expr],
        _: &[Self::Expr],
        _: &[Self::Expr],
        _: Schoolbook<'_, Self::Expr>,
    ) -> Result<(), Refusal> {
        Ok(())
    }

    fn constrain(&mut self, _: &'static str, _: Self::Expr) {}
}

fn lookup(op: Op, ty: Scalar, inputs: &[Input]) -> Entry {
    entry(op, ty, inputs).unwrap_or_else(|| panic!("{op:?} {ty:?} {inputs:?}"))
}

fn width(ty: Scalar) -> u16 {
    match ty {
        Scalar::Word(width) => u16::from(width),
        Scalar::Field(tower) => tower.bits() as u16,
        Scalar::Int(_) => unreachable!(),
    }
}

fn mask(width: u32) -> u128 {
    match width {
        128.. => u128::MAX,
        _ => (1 << width) - 1,
    }
}

fn product(name: &str) -> bool {
    matches!(name, "*" | "*%" | "quot" | "rem" | "mod")
}

fn term(ty: Scalar, value: [u128; 2]) -> Draw {
    Draw {
        value,
        width: width(ty),
        constant: false,
    }
}

fn type_text(ty: Scalar) -> String {
    match ty {
        Scalar::Word(1) => String::from("bit"),
        Scalar::Word(width @ (8 | 16 | 32 | 64)) => format!("u{width}"),
        Scalar::Word(width) => format!("(u {width})"),
        Scalar::Field(tower) => format!("gf{}", tower.bits()),
        Scalar::Int(_) => unreachable!(),
    }
}

fn literal(ty: Scalar, value: [u128; 2]) -> String {
    match ty {
        Scalar::Field(Tower::B256) => format!(
            "(as gf256 [(as gf128 {}) (as gf128 {})])",
            value[0], value[1]
        ),
        _ => format!("(as {} {})", type_text(ty), value[0]),
    }
}

fn parse(printed: &str) -> [u128; 2] {
    match printed {
        "true" => [1, 0],
        "false" => [0, 0],
        _ if printed.starts_with("(as gf256 [") => {
            let mut halves = printed.split("(as gf128 ").skip(1).map(number);

            [halves.next().unwrap(), halves.next().unwrap()]
        }
        _ => [number(printed.rsplit(' ').next().unwrap()), 0],
    }
}

fn number(printed: &str) -> u128 {
    let digits = printed.trim_end_matches([')', ']', ' ']).replace('_', "");
    match digits.strip_prefix("0x") {
        Some(hex) => u128::from_str_radix(hex, 16).unwrap(),
        None => digits.parse().unwrap(),
    }
}

fn bit_of(value: [u128; 2], at: u32) -> u128 {
    (value[(at / 128) as usize] >> (at % 128)) & 1
}

fn column<'a>(
    cs: &'a ConstraintSystem<F>,
    row: &mut Vec<Flat<F>>,
    value: [u128; 2],
) -> Expr<'a, F> {
    row.push(F::from(Block256(value)).to_hardware());

    cs.col(row.len() - 1)
}

fn build<'a, B: Backend<Expr = Expr<'a, F>>>(
    cs: &'a ConstraintSystem<F>,
    backend: &mut B,
    case: &Case,
    groups: &[[u128; 2]],
    gate: Gating<Expr<'a, F>>,
    row: &mut Vec<Flat<F>>,
    cells: &mut Vec<(usize, [u128; 2], u32)>,
) -> Out<Expr<'a, F>> {
    let mut bits: Vec<Vec<Expr<'a, F>>> = Vec::new();
    let mut words = Vec::new();

    for draw in &case.draws {
        let values: Vec<[u128; 2]> = (0..u32::from(draw.width))
            .map(|k| [bit_of(draw.value, k), 0])
            .collect();

        match draw.constant {
            true => {
                bits.push(values.iter().map(|&bit| backend.constant(bit)).collect());
                words.push(backend.constant(draw.value));
            }
            false => {
                bits.push(values.iter().map(|&bit| column(cs, row, bit)).collect());
                words.push(column(cs, row, draw.value));
            }
        }
    }

    let need = case.entry.gives();

    let faces: Vec<Faces<'_, Expr<'a, F>>> = bits
        .iter()
        .zip(&words)
        .enumerate()
        .map(|(at, (bits, &word))| {
            let read = case.entry.reads(at, need);

            Faces {
                word: read.word.then_some(word),
                bits: match read.bits {
                    true => bits.as_slice(),
                    false => &[],
                },
            }
        })
        .collect();

    let mut exprs = Vec::new();
    for (group, &value) in case.entry.kernel().cells().zip(groups) {
        match group {
            Cell::Bits(width) => {
                for k in 0..u32::from(width) {
                    let bit = [bit_of(value, k), 0];

                    cells.push((row.len(), bit, 1));
                    exprs.push(column(cs, row, bit));
                }
            }
            Cell::Field(tower) => {
                cells.push((row.len(), value, tower.bits().div_ceil(128)));
                exprs.push(column(cs, row, value));
            }
        }
    }

    let mut out = Out::default();

    let roots = Roots {
        label: "prim",
        gate,
    };

    case.entry
        .constrain(backend, roots, &faces, &exprs, need, &mut out)
        .unwrap();

    out
}

fn fill(case: &Case) -> (Vec<[u128; 2]>, [u128; 2]) {
    let operands: Vec<Operand> = case
        .draws
        .iter()
        .enumerate()
        .map(|(at, draw)| match case.operands.get(at) {
            Some(&Scalar::Field(tower)) => Operand {
                value: flat(tower, draw.value),
                width: draw.width,
                field: Some(tower),
            },
            _ => Operand {
                value: draw.value,
                width: draw.width,
                field: None,
            },
        })
        .collect();

    let kernel = case.entry.kernel();

    let mut groups = vec![[0u128; 2]; kernel.cells().count()];

    let result = kernel.fill(&operands, &mut groups).unwrap();

    let groups = kernel
        .cells()
        .zip(groups)
        .map(|(group, value)| match group {
            Cell::Field(tower) => coordinates(tower, value),
            Cell::Bits(_) => value,
        })
        .collect();

    let result = match case.result {
        Scalar::Field(tower) => coordinates(tower, result),
        _ => result,
    };

    (groups, result)
}

fn flat(tower: Tower, coordinates: [u128; 2]) -> [u128; 2] {
    let low = coordinates[0];
    let narrow = match tower {
        Tower::B8 => u128::from(Block8::from(low as u8).to_hardware().into_raw().0),
        Tower::B16 => u128::from(Block16::from(low as u16).to_hardware().into_raw().0),
        Tower::B32 => u128::from(Block32::from(low as u32).to_hardware().into_raw().0),
        Tower::B64 => u128::from(Block64::from(low as u64).to_hardware().into_raw().0),
        Tower::B128 => Block128::from(low).to_hardware().into_raw().0,
        Tower::B256 => return Block256(coordinates).to_hardware().into_raw().0,
    };

    [narrow, 0]
}

fn agree(case: &Case, mutate: bool) {
    let (groups, result) = fill(case);
    let (entry, draws) = (&case.entry, &case.draws);

    let cs = ConstraintSystem::<F>::new();
    let mut row = Vec::new();
    let mut cells = Vec::new();

    let roots = {
        let mut backend = Build::new(&cs);

        let out = build(
            &cs,
            &mut backend,
            case,
            &groups,
            Gating::Always,
            &mut row,
            &mut cells,
        );
        let roots = cs.num_roots();

        cs.constrain(out.word.unwrap());

        for &bit in &out.bits {
            cs.constrain(bit);
        }

        roots
    };

    let ast = cs.build();
    let zero = Flat::from_raw(F::ZERO);
    let evals = ast.evaluate(&row, &row);
    let holds = evals[..roots].iter().all(|eval| *eval == zero);

    let Some(expected) = case.expected else {
        assert!(!holds, "{entry:?} {draws:?}");

        return;
    };

    assert!(holds, "{entry:?} {draws:?}");
    assert_eq!(result, expected, "{entry:?} {draws:?}");
    assert_eq!(
        evals[roots],
        F::from(Block256(expected)).to_hardware(),
        "{entry:?} {draws:?}"
    );

    for (k, eval) in evals[roots + 1..].iter().enumerate() {
        assert_eq!(
            *eval,
            F::from(bit_of(expected, k as u32)).to_hardware(),
            "{entry:?} {draws:?} bit {k}"
        );
    }

    if !mutate {
        return;
    }

    for &(at, value, limbs) in &cells {
        let kept = row[at];

        for limb in 0..limbs as usize {
            let mut flipped = value;
            flipped[limb] ^= 1;

            row[at] = F::from(Block256(flipped)).to_hardware();

            let broken = ast.evaluate(&row, &row)[..roots]
                .iter()
                .any(|eval| *eval != zero);

            assert!(broken, "{entry:?} {draws:?} cell {at} limb {limb}");
        }

        row[at] = kept;
    }
}

fn degrees(case: &Case) {
    let (groups, _) = fill(case);
    let entry = &case.entry;

    let operands: Vec<u32> = case
        .draws
        .iter()
        .map(|draw| u32::from(!draw.constant))
        .collect();

    let declared = entry.degree(&operands).unwrap();

    let constraints = {
        let cs = ConstraintSystem::<F>::new();

        {
            let mut backend = Build::new(&cs);

            build(
                &cs,
                &mut backend,
                case,
                &groups,
                Gating::Always,
                &mut Vec::new(),
                &mut Vec::new(),
            );
        }

        cs.build().max_degree() as u32
    };

    let result = {
        let cs = ConstraintSystem::<F>::new();

        {
            let mut quiet = Quiet(Build::new(&cs));
            let out = build(
                &cs,
                &mut quiet,
                case,
                &groups,
                Gating::Always,
                &mut Vec::new(),
                &mut Vec::new(),
            );

            cs.constrain(out.word.unwrap());

            for &bit in &out.bits {
                cs.constrain(bit);
            }
        }

        cs.build().max_degree() as u32
    };

    let checks = {
        let mut row = Vec::new();

        let cs = ConstraintSystem::<F>::new();
        let gate = column(&cs, &mut row, [1, 0]);

        {
            let mut backend = Build::new(&cs);
            build(
                &cs,
                &mut backend,
                case,
                &groups,
                Gating::Bit(gate),
                &mut row,
                &mut Vec::new(),
            );
        }

        gated(&cs.build(), 0)
    };

    assert_eq!(constraints, declared.constraints, "{entry:?}");
    assert!(
        result == declared.result || result == 0,
        "{entry:?} {result}"
    );
    assert_eq!(checks, declared.checks, "{entry:?}");
}

fn gated(ast: &ConstraintAst<F>, gate: usize) -> u32 {
    let mut nodes: Vec<(u32, bool)> = Vec::with_capacity(ast.arena.len());
    for at in 0..ast.arena.len() {
        let join = |(x, a): (u32, bool), (y, b): (u32, bool), product: bool| match product {
            true => (x + y, a || b),
            false => (x.max(y), a || b),
        };

        let node = match ast.arena.get(ExprId(at as u32)) {
            ConstraintExpr::Cell(cell) => (1, cell.col_idx == gate && !cell.next_row),
            ConstraintExpr::Const(_) => (0, false),
            ConstraintExpr::Add(x, y) => join(nodes[x.0 as usize], nodes[y.0 as usize], false),
            ConstraintExpr::Mul(x, y) => join(nodes[x.0 as usize], nodes[y.0 as usize], true),
            ConstraintExpr::Scale(_, x) => nodes[x.0 as usize],
            ConstraintExpr::Sum(terms) => terms.iter().fold((0, false), |sum, term| {
                join(sum, nodes[term.0 as usize], false)
            }),
        };

        nodes.push(node);
    }

    ast.roots
        .iter()
        .map(|root| nodes[root.0 as usize])
        .filter(|&(_, reads)| reads)
        .map(|(degree, _)| degree - 1)
        .max()
        .unwrap_or(0)
}

fn sweep(session: &mut Session, rng: &mut Rng, mut check: impl FnMut(&Case)) {
    for width in [1u8, 2, 3, 8, 32, 64] {
        let ty = Scalar::Word(width);
        let bits = u32::from(width);

        for name in WORD_BINARY {
            check(&session.binary(name, ty, rng.value(bits), rng.value(bits)));
        }

        for name in ["-%", "-", "not"] {
            check(&session.unary(name, ty, rng.value(bits)));
        }

        for name in AMOUNTS {
            check(&session.amount(name, ty, rng.value(bits), 1));
        }

        check(&session.bit(ty, rng.value(bits), 0));
        check(&session.widen(ty, Scalar::Word(64), rng.value(bits)));
        check(&session.select(ty, [1, 0], rng.value(bits), rng.value(bits)));
    }

    for tower in TOWERS {
        let ty = Scalar::Field(tower);
        let bits = tower.bits();

        for name in FIELD_BINARY {
            check(&session.binary(name, ty, rng.value(bits), rng.value(bits)));
        }

        check(&session.unary("inv", ty, rng.value(bits)));
        check(&session.unary("sqrt", ty, rng.value(bits)));
        check(&session.select(ty, [0, 0], rng.value(bits), rng.value(bits)));
    }
}

fn terms(case: &Case) {
    let entry = case.entry;
    let need = entry.gives();

    let cs = ConstraintSystem::<F>::new();

    let mut next = 0;

    let shape = Terms::CELL.times(Terms::CELL).plus(Terms::CELL);

    let mut bits = Vec::new();
    let mut words = Vec::new();
    let mut counts = Vec::new();

    for draw in &case.draws {
        let width = usize::from(draw.width);
        match draw.constant {
            true => {
                bits.push(vec![cs.constant(F::from(0u128)); width]);
                words.push(cs.constant(F::from(0u128)));
                counts.push((Terms::CONSTANT, vec![Terms::CONSTANT; width]));
            }
            false => {
                bits.push((0..width).map(|_| product_plus(&cs, &mut next)).collect());
                words.push(product_plus(&cs, &mut next));
                counts.push((shape, vec![shape; width]));
            }
        }
    }

    let cells: usize = entry
        .kernel()
        .cells()
        .map(|cell| match cell {
            Cell::Bits(width) => usize::from(width),
            Cell::Field(_) => 1,
        })
        .sum();

    let exprs: Vec<Expr<'_, F>> = (next..next + cells).map(|at| cs.col(at)).collect();

    let faces: Vec<Faces<'_, Expr<'_, F>>> = bits
        .iter()
        .zip(&words)
        .enumerate()
        .map(|(at, (bits, &word))| {
            let read = entry.reads(at, need);

            Faces {
                word: read.word.then_some(word),
                bits: match read.bits {
                    true => bits.as_slice(),
                    false => &[],
                },
            }
        })
        .collect();

    let counted: Vec<Faces<'_, Terms>> = counts
        .iter()
        .enumerate()
        .map(|(at, (word, bits))| {
            let read = entry.reads(at, need);

            Faces {
                word: read.word.then_some(*word),
                bits: match read.bits {
                    true => bits.as_slice(),
                    false => &[],
                },
            }
        })
        .collect();

    let mut out = Out::default();
    let roots = Roots {
        label: "prim",
        gate: Gating::Always,
    };

    entry
        .constrain(
            &mut Quiet(Build::new(&cs)),
            roots,
            &faces,
            &exprs,
            need,
            &mut out,
        )
        .unwrap();

    if let Some(word) = out.word {
        cs.constrain(word);
    }

    for &bit in &out.bits {
        cs.constrain(bit);
    }

    let mut tallied = Out::default();
    let roots = Roots {
        label: "prim",
        gate: Gating::Always,
    };

    entry
        .constrain(
            &mut TermCount,
            roots,
            &counted,
            &vec![Terms::CELL; cells],
            need,
            &mut tallied,
        )
        .unwrap();

    let declared: Vec<Terms> = tallied
        .word
        .into_iter()
        .chain(tallied.bits.iter().copied())
        .collect();

    assert_eq!(measure(&cs.build()), declared, "{entry:?}");
}

fn product_plus<'a>(cs: &'a ConstraintSystem<F>, next: &mut usize) -> Expr<'a, F> {
    *next += 3;

    cs.col(*next - 3) * cs.col(*next - 2) + cs.col(*next - 1)
}

fn rows(rng: &mut Rng, bits: u32, mut draw: impl FnMut(&mut Rng, u32) -> Case) -> Vec<Case> {
    (0..16)
        .map(|_| {
            (0..=bits)
                .map(|shift| draw(rng, shift))
                .find(|case| case.expected.is_some())
                .unwrap_or_else(|| panic!("no accepted draw"))
        })
        .collect()
}

fn scribble(rows: &[Case]) {
    let (entry, types, result_ty) = (rows[0].entry, &rows[0].operands, rows[0].result);

    // One hekate column holds each operand, which no `gf256` fits
    assert!(
        types.iter().all(|&ty| width(ty) <= 128) && width(result_ty) <= 128,
        "{entry:?}"
    );

    let mut cx = Circuit::<F>::new("prim", 16).unwrap();
    let mut layout = Vec::new();
    let mut mutated = Vec::new();
    let mut faces_at = Vec::new();
    let mut spares = Vec::new();

    for &ty in types {
        let storage = operand_storage(ty);

        layout.push(storage);

        match storage {
            ColumnType::B128 => {
                let column = cx.column(storage);

                faces_at.push((Vec::new(), column.index()));
            }
            _ => {
                let packed = cx.expand_bits(1, storage);
                let word = cx.reuse_pass_through(&packed);
                let bits = packed.bits(0);

                let at = (0..usize::from(width(ty)))
                    .map(|k| bits.at(k).index())
                    .collect();

                faces_at.push((at, word.at(0).index()));

                let spare: Vec<(usize, usize)> = (usize::from(width(ty))..bits.len())
                    .map(|k| (k, bits.at(k).index()))
                    .collect();

                spares.push(spare);
            }
        }
    }

    let mut cells_at = Vec::new();
    for group in entry.kernel().cells() {
        match group {
            Cell::Bits(width) => {
                let columns = cx.columns(usize::from(width), ColumnType::Bit);

                for k in 0..usize::from(width) {
                    mutated.push(layout.len());
                    cells_at.push((columns.at(k).index(), layout.len(), ColumnType::Bit));
                    layout.push(ColumnType::Bit);
                }
            }
            Cell::Field(tower) => {
                let storage = operand_storage(Scalar::Field(tower));
                let column = cx.column(storage);

                mutated.push(layout.len());
                cells_at.push((column.index(), layout.len(), storage));
                layout.push(storage);
            }
        }
    }

    let result_storage = result_storage(result_ty);
    let result = cx.column(result_storage);
    let result_at = layout.len();

    mutated.push(result_at);
    layout.push(result_storage);

    {
        let cs = cx.cs();
        let mut backend = Build::new(cs);

        let bits: Vec<Vec<Expr<'_, F>>> = faces_at
            .iter()
            .map(|(at, _)| at.iter().map(|&at| cs.col(at)).collect())
            .collect();

        let faces: Vec<Faces<'_, Expr<'_, F>>> = bits
            .iter()
            .zip(&faces_at)
            .map(|(bits, &(_, word))| Faces {
                word: Some(cs.col(word)),
                bits,
            })
            .collect();

        let exprs: Vec<Expr<'_, F>> = cells_at.iter().map(|&(at, _, _)| cs.col(at)).collect();

        let need = Need {
            word: true,
            bits: false,
        };

        let mut out = Out::default();

        let roots = Roots {
            label: "prim",
            gate: Gating::Always,
        };

        entry
            .constrain(&mut backend, roots, &faces, &exprs, need, &mut out)
            .unwrap();

        cs.constrain(cs.col(result.index()) + out.word.unwrap());

        for spare in spares.iter().filter(|spare| !spare.is_empty()) {
            let terms: Vec<Expr<'_, F>> = spare
                .iter()
                .map(|&(k, at)| cs.scale(F::from(1u128 << k), cs.col(at)))
                .collect();

            cs.constrain(cs.sum(&terms));
        }
    }

    let program = cx.compile().unwrap();

    let mut tb = TraceBuilder::new(&layout, 4).unwrap();
    for (row, case) in rows.iter().enumerate() {
        let (groups, value) = fill(case);
        for (at, draw) in case.draws.iter().enumerate() {
            set(&mut tb, layout[at], at, row, draw.value[0]);
        }

        let mut at = 0;
        for (group, &group_value) in entry.kernel().cells().zip(&groups) {
            match group {
                Cell::Bits(width) => {
                    for k in 0..u32::from(width) {
                        let (_, column, storage) = cells_at[at];
                        set(&mut tb, storage, column, row, bit_of(group_value, k));

                        at += 1;
                    }
                }
                Cell::Field(_) => {
                    let (_, column, storage) = cells_at[at];
                    set(&mut tb, storage, column, row, group_value[0]);

                    at += 1;
                }
            }
        }

        set(&mut tb, result_storage, result_at, row, value[0]);
    }

    let witness = ProgramWitness::new(tb.build());
    let instance = ProgramInstance::new(16, Vec::new());
    let config = ScribbleConfig::default()
        .include_cols(mutated)
        .mutations(CELL_MUTATIONS)
        .cases(64);

    assert_all_caught(&program, &instance, &witness, config);
}

fn operand_storage(ty: Scalar) -> ColumnType {
    match width(ty) {
        0..=8 => ColumnType::B8,
        9..=16 => ColumnType::B16,
        17..=32 => ColumnType::B32,
        33..=64 => ColumnType::B64,
        _ => ColumnType::B128,
    }
}

fn result_storage(ty: Scalar) -> ColumnType {
    match ty {
        Scalar::Word(1) => ColumnType::Bit,
        _ => operand_storage(ty),
    }
}

fn set(tb: &mut TraceBuilder, ty: ColumnType, column: usize, row: usize, value: u128) {
    match ty {
        ColumnType::Bit => tb.set_bit(column, row, Bit::from(value)),
        ColumnType::B8 => tb.set_b8(column, row, Block8::from(value)),
        ColumnType::B16 => tb.set_b16(column, row, Block16::from(value)),
        ColumnType::B32 => tb.set_b32(column, row, Block32::from(value)),
        ColumnType::B64 => tb.set_b64(column, row, Block64::from(value)),
        _ => tb.set_b128(column, row, Block128::from(value)),
    }
    .unwrap();
}

fn witnesses(case: &Case, skip: Option<usize>, flat: &[Flat<F>]) -> (usize, usize) {
    let (groups, _) = fill(case);

    let cs = ConstraintSystem::<F>::new();

    let mut row = Vec::new();
    let mut cells = Vec::new();

    let (roots, bit_faces) = {
        let mut backend = Build::new(&cs);

        let out = build(
            &cs,
            &mut backend,
            case,
            &groups,
            Gating::Always,
            &mut row,
            &mut cells,
        );
        let roots = cs.num_roots();

        cs.constrain(out.word.unwrap());

        for &bit in &out.bits {
            cs.constrain(bit);
        }

        (roots, out.bits.len())
    };

    let ast = cs.build();

    let faces: Option<Vec<Flat<F>>> = case.expected.map(|value| {
        let bits = (0..bit_faces).map(|k| flat[bit_of(value, k as u32) as usize]);

        std::iter::once(flat[value[0] as usize])
            .chain(bits)
            .collect()
    });

    let radix: Vec<usize> = case
        .entry
        .kernel()
        .cells()
        .flat_map(|group| match group {
            Cell::Bits(width) => vec![2; usize::from(width)],
            Cell::Field(Tower::B8) => vec![256],
            Cell::Field(tower) => panic!("{tower:?}"),
        })
        .collect();

    let honest: Vec<usize> = cells
        .iter()
        .map(|&(_, value, _)| value[0] as usize)
        .collect();

    let mut digits = vec![0; radix.len()];
    let (mut holding, mut extras) = (0, 0);

    for index in 0..radix.iter().product::<usize>() {
        let mut rest = index;
        for ((digit, &base), &(at, _, _)) in digits.iter_mut().zip(&radix).zip(&cells) {
            *digit = rest % base;
            rest /= base;
            row[at] = flat[*digit];
        }

        let evals = ast.evaluate(&row, &row);
        let holds = evals[..roots]
            .iter()
            .enumerate()
            .all(|(at, eval)| Some(at) == skip || *eval == flat[0]);

        if holds {
            let faithful = digits == honest && faces.as_deref() == Some(&evals[roots..]);

            holding += 1;
            extras += usize::from(!faithful);
        }
    }

    (holding, extras)
}

fn holds_gated(case: &Case, gate: u128) -> bool {
    let (groups, _) = fill(case);

    let mut row = Vec::new();

    let cs = ConstraintSystem::<F>::new();
    let at = column(&cs, &mut row, [gate, 0]);

    {
        let mut backend = Build::new(&cs);
        build(
            &cs,
            &mut backend,
            case,
            &groups,
            Gating::Bit(at),
            &mut row,
            &mut Vec::new(),
        );
    }

    let zero = Flat::from_raw(F::ZERO);

    cs.build()
        .evaluate(&row, &row)
        .iter()
        .all(|eval| *eval == zero)
}

fn holds_never(case: &Case, cell: Option<u128>) -> bool {
    let (groups, _) = fill(case);

    let mut row = Vec::new();
    let mut cells = Vec::new();

    let cs = ConstraintSystem::<F>::new();

    {
        let mut backend = Build::new(&cs);
        build(
            &cs,
            &mut backend,
            case,
            &groups,
            Gating::Never,
            &mut row,
            &mut cells,
        );
    }

    if let Some(value) = cell {
        for &(at, _, _) in &cells {
            row[at] = F::from(value).to_hardware();
        }
    }

    let zero = Flat::from_raw(F::ZERO);

    cs.build()
        .evaluate(&row, &row)
        .iter()
        .all(|eval| *eval == zero)
}

fn failing(case: &Case, groups: &[[u128; 2]]) -> usize {
    let mut row = Vec::new();
    let mut cells = Vec::new();

    let cs = ConstraintSystem::<F>::new();

    {
        let mut backend = Build::new(&cs);
        build(
            &cs,
            &mut backend,
            case,
            groups,
            Gating::Always,
            &mut row,
            &mut cells,
        );
    }

    let zero = Flat::from_raw(F::ZERO);

    cs.build()
        .evaluate(&row, &row)
        .iter()
        .filter(|&&eval| eval != zero)
        .count()
}

#[test]
fn every_witness_op_of_staged_circuit_has_entry() {
    let mut sources = SourceMap::default();
    let file = sources
        .load("covered.hk", COVERED.as_bytes().to_vec())
        .unwrap();

    let mut interp = Interpreter::new(Limits::default()).unwrap();

    interp
        .load(&sources, file)
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&sources)));

    let text = interp
        .stage("c", &[])
        .and_then(|staged| staged.render(&interp, &sources))
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&sources)));

    let seen: BTreeSet<&str> = text
        .match_indices("(prim ")
        .map(|(at, opening)| {
            let rest = &text[at + opening.len()..];

            &rest[..rest.find(')').unwrap()]
        })
        .collect();

    let covered: BTreeSet<&str> = WORD_BINARY
        .into_iter()
        .chain(FIELD_BINARY)
        .chain(AMOUNTS)
        .chain(["inc", "dec", "not", "bit", "slice", "as", "inv", "sqrt"])
        .collect();

    assert!(seen.is_subset(&covered), "{:?}", seen.difference(&covered));
}

#[test]
fn word_entries_agree_with_evaluator_at_every_width() {
    let mut session = Session::new();
    let mut rng = Rng(1);

    for width in 1..=64u8 {
        let ty = Scalar::Word(width);
        let bits = u32::from(width);

        for name in WORD_BINARY {
            for _ in 0..DRAWS {
                let case = session.binary(name, ty, rng.value(bits), rng.value(bits));

                agree(&case, width <= 16 || !product(name));
            }
        }

        for name in ["quot", "rem", "mod"] {
            for y in [0, 1, mask(bits)] {
                agree(
                    &session.binary(name, ty, rng.value(bits), [y, 0]),
                    width <= 16,
                );
            }

            let power = 1 << (rng.next() % u64::from(width));
            let odd = (rng.value(bits)[0] | 3) & mask(bits);

            for by in [0, 1, power, odd, mask(bits)] {
                agree(&session.amount(name, ty, rng.value(bits), by), width <= 16);
                agree(
                    &session.constant(name, ty, rng.value(bits), [by, 0]),
                    width <= 16,
                );
            }
        }

        for name in ["-%", "-", "not"] {
            for _ in 0..DRAWS {
                agree(&session.unary(name, ty, rng.value(bits)), true);
            }
        }

        for name in ["inc", "dec", "+%", "-", "<"] {
            for _ in 0..DRAWS {
                let case = session.constant(name, ty, rng.value(bits), rng.value(bits));

                agree(&case, true);
            }
        }

        for name in AMOUNTS {
            for _ in 0..DRAWS {
                let by = u128::from(rng.next() % (u64::from(width) + 3));

                agree(&session.amount(name, ty, rng.value(bits), by), true);
            }
        }

        for _ in 0..DRAWS {
            let at = u128::from(rng.next() % u64::from(width));

            agree(&session.bit(ty, rng.value(bits), at), true);
        }

        for _ in 0..DRAWS {
            let from = rng.next() % u64::from(width);
            let to = from + 1 + rng.next() % (u64::from(width) - from);
            let result = Scalar::Word((to - from) as u8);

            let case = session.slice(
                &[(ty, rng.value(bits))],
                u128::from(from),
                u128::from(to),
                result,
            );

            agree(&case, true);
        }

        for _ in 0..DRAWS {
            let to = width + (rng.next() % (65 - u64::from(width))) as u8;

            agree(&session.widen(ty, Scalar::Word(to), rng.value(bits)), true);
        }

        for _ in 0..DRAWS {
            let case = session.select(ty, rng.value(1), rng.value(bits), rng.value(bits));

            agree(&case, true);
        }

        for _ in 0..DRAWS {
            let case = session.int_arm(ty, rng.value(1), rng.value(bits), rng.value(bits));

            agree(&case, true);
        }
    }
}

#[test]
fn slices_across_pieces_agree_with_evaluator() {
    let mut session = Session::new();
    let mut rng = Rng(2);

    for _ in 0..256 {
        let widths: Vec<u8> = (0..2 + rng.next() % 3)
            .map(|_| 1 + (rng.next() % 64) as u8)
            .collect();

        let total: u64 = widths.iter().map(|&width| u64::from(width)).sum();
        let from = rng.next() % total;
        let to = from + 1 + rng.next() % (total - from).min(64);

        let pieces: Vec<(Scalar, [u128; 2])> = widths
            .iter()
            .map(|&width| (Scalar::Word(width), rng.value(u32::from(width))))
            .collect();

        let result = Scalar::Word((to - from) as u8);
        let case = session.slice(&pieces, u128::from(from), u128::from(to), result);

        agree(&case, true);
    }

    for tower in TOWERS {
        let pieces: Vec<(Scalar, [u128; 2])> = (0..tower.bits() / 8)
            .map(|_| (Scalar::Word(8), rng.value(8)))
            .collect();

        let to = u128::from(tower.bits());
        let case = session.slice(&pieces, 0, to, Scalar::Field(tower));

        agree(&case, true);
    }
}

#[test]
fn field_entries_agree_with_evaluator_at_every_tower() {
    let mut session = Session::new();
    let mut rng = Rng(3);

    for tower in TOWERS {
        let ty = Scalar::Field(tower);
        let bits = tower.bits();

        for name in FIELD_BINARY {
            for _ in 0..DRAWS {
                agree(
                    &session.binary(name, ty, rng.value(bits), rng.value(bits)),
                    true,
                );
            }
        }

        for name in ["inv", "sqrt"] {
            for _ in 0..DRAWS {
                agree(&session.unary(name, ty, rng.value(bits)), true);
            }

            agree(&session.unary(name, ty, [0, 0]), true);
        }

        agree(&session.binary("/", ty, rng.value(bits), [0, 0]), true);

        for name in ["inc", "dec"] {
            for _ in 0..DRAWS {
                agree(&session.constant(name, ty, rng.value(bits), [1, 0]), true);
            }
        }

        for wider in TOWERS.into_iter().filter(|wider| wider.bits() >= bits) {
            for _ in 0..DRAWS {
                agree(
                    &session.widen(ty, Scalar::Field(wider), rng.value(bits)),
                    true,
                );
            }
        }

        for _ in 0..DRAWS {
            agree(&session.widen(Scalar::Word(1), ty, rng.value(1)), true);
        }

        for _ in 0..DRAWS {
            let at = u128::from(rng.next() % u64::from(bits));

            agree(&session.bit(ty, rng.value(bits), at), true);
        }

        for _ in 0..DRAWS {
            let from = rng.next() % u64::from(bits);
            let to = from + 1 + rng.next() % (u64::from(bits) - from).min(64);
            let result = Scalar::Word((to - from) as u8);

            let case = session.slice(
                &[(ty, rng.value(bits))],
                u128::from(from),
                u128::from(to),
                result,
            );

            agree(&case, true);
        }

        for _ in 0..DRAWS {
            let case = session.select(ty, rng.value(1), rng.value(bits), rng.value(bits));

            agree(&case, true);
        }
    }
}

#[test]
fn declared_degrees_match_constraints_and_results() {
    let mut session = Session::new();
    let mut rng = Rng(4);

    sweep(&mut session, &mut rng, degrees);
}

#[test]
fn word_entries_catch_every_scribbled_cell() {
    let mut session = Session::new();
    let mut rng = Rng(5);

    for width in WIDTHS {
        let ty = Scalar::Word(width);
        let bits = u32::from(width);

        for name in WORD_BINARY {
            if product(name) && width > 33 {
                continue;
            }

            let cases = rows(&mut rng, bits, |rng, shift| {
                let (x, y) = (rng.value(bits)[0] >> shift, rng.value(bits)[0] >> shift);

                session.binary(name, ty, [x, 0], [y, 0])
            });

            scribble(&cases);
        }

        for name in ["-%", "-", "not"] {
            let cases = rows(&mut rng, bits, |rng, shift| {
                session.unary(name, ty, [rng.value(bits)[0] >> shift, 0])
            });

            scribble(&cases);
        }

        for name in AMOUNTS {
            let by = u128::from(rng.next() % (u64::from(width) + 1));

            let cases = rows(&mut rng, bits, |rng, _| {
                session.amount(name, ty, rng.value(bits), by)
            });

            scribble(&cases);
        }

        for name in ["quot", "rem", "mod"] {
            if width > 33 {
                continue;
            }

            for by in [0, (rng.value(bits)[0] | 3) & mask(bits)] {
                let cases = rows(&mut rng, bits, |rng, _| {
                    session.amount(name, ty, rng.value(bits), by)
                });

                scribble(&cases);
            }
        }

        let at = u128::from(rng.next() % u64::from(width));
        let cases = rows(&mut rng, bits, |rng, _| {
            session.bit(ty, rng.value(bits), at)
        });

        scribble(&cases);

        let cases = rows(&mut rng, bits, |rng, _| {
            session.widen(ty, Scalar::Word(64), rng.value(bits))
        });

        scribble(&cases);

        let cases = rows(&mut rng, bits, |rng, _| {
            session.select(ty, rng.value(1), rng.value(bits), rng.value(bits))
        });

        scribble(&cases);
    }
}

#[test]
fn field_entries_catch_every_scribbled_cell() {
    let mut session = Session::new();
    let mut rng = Rng(6);

    for tower in TOWERS.into_iter().filter(|tower| tower.bits() <= 128) {
        let ty = Scalar::Field(tower);
        let bits = tower.bits();

        for name in FIELD_BINARY {
            let cases = rows(&mut rng, bits, |rng, _| {
                session.binary(name, ty, rng.value(bits), rng.value(bits))
            });

            scribble(&cases);
        }

        for name in ["inv", "sqrt"] {
            let cases = rows(&mut rng, bits, |rng, _| {
                session.unary(name, ty, rng.value(bits))
            });

            scribble(&cases);
        }

        let cases = rows(&mut rng, bits, |rng, _| {
            session.select(ty, rng.value(1), rng.value(bits), rng.value(bits))
        });

        scribble(&cases);
    }
}

#[test]
fn bit_beside_field_agrees_with_evaluator_at_every_tower() {
    let mut session = Session::new();
    let mut rng = Rng(7);

    let bit = Scalar::Word(1);

    for tower in TOWERS {
        let ty = Scalar::Field(tower);
        let bits = tower.bits();

        for name in FIELD_BINARY {
            for _ in 0..DRAWS {
                let (x, b) = ((ty, rng.value(bits)), (bit, rng.value(1)));
                for case in [session.mixed(name, ty, x, b), session.mixed(name, ty, b, x)] {
                    agree(&case, true);
                    degrees(&case);
                }
            }
        }

        for _ in 0..DRAWS {
            let (c, x, b) = (rng.value(1), (ty, rng.value(bits)), (bit, rng.value(1)));
            for case in [session.arms(ty, c, x, b), session.arms(ty, c, b, x)] {
                agree(&case, true);
                degrees(&case);
            }
        }
    }
}

#[test]
fn entries_refuse_short_faces_and_counts() {
    let ty = Scalar::Word(8);
    let pair = [Input::Term(ty), Input::Term(ty)];

    let add = lookup(Op::Prim("+"), ty, &pair);
    let equal = lookup(Op::Prim("="), Scalar::Word(1), &pair);
    let gf8 = Scalar::Field(Tower::B8);
    let product = lookup(Op::Prim("*"), gf8, &[Input::Term(gf8), Input::Term(gf8)]);
    let slice = lookup(
        Op::Prim("slice"),
        ty,
        &[
            Input::Term(ty),
            Input::Term(ty),
            Input::Int(4),
            Input::Int(12),
        ],
    );

    let cs = ConstraintSystem::<F>::new();

    let mut backend = Build::new(&cs);
    let mut out = Out::default();

    let roots = Roots {
        label: "prim",
        gate: Gating::Always,
    };

    let bits: Vec<Expr<'_, F>> = (0..8).map(|at| cs.col(at)).collect();
    let whole = Faces {
        word: None,
        bits: &bits,
    };
    let short = Faces {
        word: None,
        bits: &bits[..7],
    };
    let empty = Faces {
        word: None,
        bits: &[],
    };
    let field = Faces {
        word: Some(bits[0]),
        bits: &[],
    };

    assert_eq!(
        add.constrain(
            &mut backend,
            roots,
            &[whole, short],
            &[],
            add.gives(),
            &mut out
        ),
        Err(Refusal::Face { operand: 1 })
    );
    assert_eq!(
        equal.constrain(
            &mut backend,
            roots,
            &[empty, whole],
            &[],
            equal.gives(),
            &mut out
        ),
        Err(Refusal::Face { operand: 0 })
    );
    assert_eq!(
        add.constrain(&mut backend, roots, &[whole], &[], add.gives(), &mut out),
        Err(Refusal::Count {
            expected: 2,
            got: 1
        })
    );
    assert_eq!(
        slice.constrain(
            &mut backend,
            roots,
            &[whole, short],
            &[],
            slice.gives(),
            &mut out
        ),
        Err(Refusal::Pieces {
            expected: 16,
            got: 15
        })
    );
    assert_eq!(
        product.constrain(
            &mut backend,
            roots,
            &[field, field],
            &[],
            Need {
                word: true,
                bits: true
            },
            &mut out
        ),
        Err(Refusal::Need)
    );
    assert_eq!(
        add.constrain(
            &mut backend,
            roots,
            &[whole, whole],
            &bits[..6],
            add.gives(),
            &mut out
        ),
        Err(Refusal::Cells {
            expected: 7,
            got: 6
        })
    );
    assert_eq!(
        add.degree(&[1]),
        Err(Refusal::Count {
            expected: 2,
            got: 1
        })
    );
}

#[test]
fn build_refuses_cells_off_schoolbook_layout() {
    let cs = ConstraintSystem::<F>::new();
    let mut backend = Build::new(&cs);

    let cells: Vec<Expr<'_, F>> = (0..14).map(|at| cs.col(at)).collect();
    let (x, rest) = cells.split_at(2);
    let (y, rest) = rest.split_at(2);
    let (pp0, rest) = rest.split_at(2);
    let (carry, product) = rest.split_at(4);

    let whole = Schoolbook {
        pp0,
        sums: &[],
        carries: &[carry],
    };

    let refused = [
        (&x[..0], y, product, whole),
        (x, &y[..0], product, whole),
        (x, &y[..1], product, whole),
        (x, y, &product[..3], whole),
        (
            x,
            y,
            product,
            Schoolbook {
                pp0: &pp0[..1],
                ..whole
            },
        ),
        (
            x,
            y,
            product,
            Schoolbook {
                sums: &[carry],
                ..whole
            },
        ),
        (
            x,
            y,
            product,
            Schoolbook {
                carries: &[&carry[..3]],
                ..whole
            },
        ),
    ];

    for (x, y, product, scratch) in refused {
        assert!(matches!(
            backend.schoolbook_mul(x, y, product, scratch),
            Err(Refusal::Shape(errors::Error::Protocol {
                protocol: "int_arith",
                ..
            }))
        ));
    }

    assert_eq!(cs.num_roots(), 0);

    assert_eq!(backend.schoolbook_mul(x, y, product, whole), Ok(()));
    assert_ne!(cs.num_roots(), 0);
}

#[test]
fn entries_refuse_widths_past_table() {
    for ty in [Scalar::Word(0), Scalar::Word(65), Scalar::Int(0)] {
        assert_eq!(
            entry(Op::Prim("+"), ty, &[Input::Term(ty), Input::Term(ty)]),
            None
        );
        assert_eq!(
            entry(Op::Prim("rotl"), ty, &[Input::Term(ty), Input::Int(1)]),
            None
        );
    }

    let widened = entry(
        Op::Prim("as"),
        Scalar::Word(65),
        &[Input::Term(Scalar::Word(8))],
    );

    assert_eq!(widened, None);
}

#[test]
fn entries_admit_only_their_fill() {
    let mut session = Session::new();
    let flat: Vec<Flat<F>> = (0..256u128)
        .map(|value| F::from(value).to_hardware())
        .collect();

    let unique = |case: &Case| {
        let accepted = usize::from(case.expected.is_some());
        assert_eq!(
            witnesses(case, None, &flat),
            (accepted, 0),
            "{:?} {:?}",
            case.entry,
            case.draws
        );
    };

    for width in 1..=4u8 {
        let ty = Scalar::Word(width);
        let values = 1u128 << width;

        for x in 0..values {
            for name in ["-%", "-", "not"] {
                unique(&session.unary(name, ty, [x, 0]));
            }

            for name in ["inc", "dec"] {
                unique(&session.constant(name, ty, [x, 0], [1, 0]));
            }

            for y in 0..values {
                for name in WORD_BINARY {
                    match (name, width) {
                        ("*", 3..) | ("quot" | "rem" | "mod", 2..) => {}
                        _ => unique(&session.binary(name, ty, [x, 0], [y, 0])),
                    }
                }

                for name in ["+%", "-", "<"] {
                    unique(&session.constant(name, ty, [x, 0], [y, 0]));
                }

                for name in ["quot", "rem", "mod"] {
                    if width <= 3 {
                        unique(&session.amount(name, ty, [x, 0], y));
                    }
                }
            }
        }
    }

    let gf8 = Scalar::Field(Tower::B8);

    for x in 0..256 {
        unique(&session.unary("inv", gf8, [x, 0]));
        unique(&session.unary("sqrt", gf8, [x, 0]));
        unique(&session.binary("/", gf8, [0x35, 0], [x, 0]));

        for y in [0, 0x53] {
            unique(&session.binary("=", gf8, [x, 0], [y, 0]));
        }
    }

    let freed = [
        (session.binary("=", gf8, [0x35, 0], [0x35, 0]), 2),
        (session.binary("+", Scalar::Word(4), [5, 0], [6, 0]), 0),
    ];

    for (case, root) in &freed {
        let (_, extras) = witnesses(case, Some(*root), &flat);
        assert!(extras > 0, "{:?} {root}", case.entry);
    }
}

#[test]
fn checks_lapse_off_their_gate_and_refuse_on_it() {
    let mut session = Session::new();

    let u8 = Scalar::Word(8);
    let gf8 = Scalar::Field(Tower::B8);

    let refused = [
        session.binary("+", u8, [255, 0], [1, 0]),
        session.binary("-", u8, [0, 0], [1, 0]),
        session.binary("*", u8, [16, 0], [16, 0]),
        session.unary("-", u8, [1, 0]),
        session.constant("inc", u8, [255, 0], [1, 0]),
        session.constant("dec", u8, [0, 0], [1, 0]),
        session.unary("inv", gf8, [0, 0]),
        session.binary("/", gf8, [1, 0], [0, 0]),
    ];

    for case in &refused {
        assert_eq!(case.expected, None, "{:?}", case.entry);
        assert!(case.entry.checks(), "{:?}", case.entry);
        assert!(holds_gated(case, 0), "{:?}", case.entry);
        assert!(!holds_gated(case, 1), "{:?}", case.entry);
    }
}

#[test]
fn divide_matches_reference_at_every_width() {
    let mut rng = Rng(1);
    for width in 1..=64u8 {
        let bits = u32::from(width);
        let mask = mask(bits) as u64;

        for _ in 0..DRAWS {
            let (x, y) = (rng.value(bits)[0] as u64, rng.value(bits)[0] as u64);
            assert_eq!(
                divide::words(u16::from(width), x, y),
                (
                    x.checked_div(y).unwrap_or(mask),
                    x.checked_rem(y).unwrap_or(x)
                ),
                "{width} {x} {y}"
            );
        }
    }
}

#[test]
fn never_gate_drops_checks() {
    let mut session = Session::new();

    let u8 = Scalar::Word(8);
    let gf8 = Scalar::Field(Tower::B8);

    let refused = [
        session.binary("+", u8, [255, 0], [1, 0]),
        session.unary("inv", gf8, [0, 0]),
    ];

    for case in &refused {
        assert!(holds_never(case, None), "{:?}", case.entry);
    }

    let inverse = session.unary("inv", gf8, [0, 0]);

    assert!(!holds_never(&inverse, Some(1)), "{:?}", inverse.entry);
}

#[test]
fn declared_terms_match() {
    let mut session = Session::new();
    let mut rng = Rng(4);

    sweep(&mut session, &mut rng, terms);
}

#[test]
fn products_distribute_into_terms() {
    let sum = Terms::CELL.times(Terms::CELL).plus(Terms::CELL);

    // (xy + z)(uv + w) spreads to xyuv + xyw + zuv + zw
    assert_eq!(sum.times(sum).count(), 4);

    // (1 + x)·y stays one product of two linear factors
    assert_eq!(
        Terms::CONSTANT.plus(Terms::CELL).times(Terms::CELL).count(),
        1
    );

    assert_eq!(Terms::CONSTANT.times(sum), sum);
}

#[test]
fn word_input_widths() {
    for width in 1..=u8::MAX {
        match 1u128.checked_shl(u32::from(width)) {
            Some(past) => {
                assert_eq!(fill::word(past - 1, width), Ok(past - 1), "{width}");
                assert_eq!(
                    fill::word(past, width),
                    Err(fill::Error::Wide { width }),
                    "{width}"
                );
            }
            None => assert_eq!(fill::word(u128::MAX, width), Ok(u128::MAX), "{width}"),
        }
    }
}

#[test]
fn division_forgeries() {
    let mut session = Session::new();
    let mut rng = Rng(7);

    for width in [2u8, 3, 8, 32, 64] {
        let ty = Scalar::Word(width);
        let bits = u32::from(width);
        let n = u16::from(width);

        for name in ["quot", "rem"] {
            for _ in 0..DRAWS {
                let x = rng.value(bits)[0] | (1 << (bits - 1));
                let y = (rng.value(bits)[0] >> (bits / 2)).max(1);

                let (q, r) = (x / y, x % y);

                let case = session.binary(name, ty, [x, 0], [y, 0]);
                let honest = division(n, y, q, r);

                assert_eq!(honest, fill(&case).0, "{name} {x} {y}");
                assert_eq!(failing(&case, &honest), 0, "{name} {x} {y}");
                assert_eq!(
                    failing(&case, &division(n, y, q - 1, r + y)),
                    1,
                    "{name} {x} {y}"
                );

                let case = session.binary(name, ty, [x, 0], [0, 0]);

                assert_eq!(failing(&case, &division(n, 0, 0, x)), 1, "{name} {x}");
            }
        }
    }

    // At width 8, 173·3 = 519 keeps 7 below its overflow and 2·100 + 61 = 261
    // keeps 5 below its top carry: each pair breaks that one hold alone.
    let ty = Scalar::Word(8);

    let case = session.binary("quot", ty, [7, 0], [3, 0]);
    assert_eq!(failing(&case, &division(8, 3, 173, 0)), 1);

    let case = session.binary("quot", ty, [5, 0], [100, 0]);
    assert_eq!(failing(&case, &division(8, 100, 2, 61)), 1);
}

#[test]
fn scaled_division_forgeries() {
    let mut session = Session::new();
    let mut rng = Rng(8);

    for width in [2u8, 3, 8, 32, 64] {
        let ty = Scalar::Word(width);
        let bits = u32::from(width);
        let n = u16::from(width);

        for name in ["quot", "rem"] {
            for _ in 0..DRAWS {
                let divisor = (rng.value(bits)[0] >> (bits / 2)) | 3;
                let x = (rng.value(bits)[0] | (1 << (bits - 1))).max(divisor);

                let (q, r) = (x / divisor, x % divisor);

                let case = session.amount(name, ty, [x, 0], divisor);
                let honest = scaled(n, divisor, q, r);

                assert_eq!(honest, fill(&case).0, "{name} {x} {divisor}");
                assert_eq!(failing(&case, &honest), 0, "{name} {x} {divisor}");
                assert_eq!(
                    failing(&case, &scaled(n, divisor, q - 1, r + divisor)),
                    1,
                    "{name} {x} {divisor}"
                );
            }
        }
    }
}

#[test]
fn divisor_cells() {
    let word = Scalar::Word(32);
    let count = |kernel: Kernel| -> usize {
        kernel
            .cells()
            .map(|group| match group {
                Cell::Bits(width) => usize::from(width),
                Cell::Field(_) => 1,
            })
            .sum()
    };

    let cells = |name, divisor| {
        let kernel = lookup(Op::Prim(name), word, &[Input::Term(word), divisor]).kernel();

        (kernel.lowering, count(kernel))
    };

    let product = count(Kernel {
        lowering: Lowering::Mul { checked: true },
        width: 32,
    });

    assert_eq!(
        cells("quot", Input::Int(8)),
        (Lowering::Index(Index::Shr(3)), 0)
    );
    assert_eq!(
        cells("rem", Input::Constant(word, [8, 0])),
        (Lowering::Index(Index::Low(3)), 0)
    );
    assert_eq!(cells("mod", Input::Int(0)).1, 0);

    // 2^32 is the first divisor a u32 cannot hold
    let past = [Input::Term(word), Input::Int(1 << 32)];
    assert!(entry(Op::Prim("quot"), word, &past).is_none());

    // q and r, then for 3 = 0b11 one product chain,
    // the sum's chain and the comparison's.
    assert_eq!(cells("quot", Input::Int(3)).1, 2 * 32 + 3 * 31);

    // q and r, the checked product, the sum's and
    // comparison's chains, the zero test's two cells.
    assert_eq!(
        cells("quot", Input::Term(word)).1,
        2 * 32 + product + 2 * 31 + 2
    );
}
