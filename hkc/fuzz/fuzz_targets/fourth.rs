// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

#![no_main]

use std::env;
use std::fmt::{self, Write as _};
use std::path::PathBuf;
use std::sync::LazyLock;

use hkc::eval::{Interpreter, Limits};
use hkc::project::Vector;
use hkc::source::SourceMap;
use hkc::test;
use libfuzzer_sys::fuzz_target;

const CIRCUIT: &str = "fuzz.case/c";

const WIDTHS: [u32; 5] = [1, 8, 16, 32, 64];
const TOWERS: [u32; 6] = [8, 16, 32, 64, 128, 256];

const WORD_BINARY: [&str; 13] = [
    "+%", "-%", "*%", "xor", "and", "or", "max", "min", "quot", "rem", "+", "-", "*",
];
const WORD_COMPARE: [&str; 3] = ["<", "<=", "="];
const WORD_SHIFT: [&str; 4] = ["shl", "shr", "rotl", "rotr"];
const WORD_UNARY: [&str; 2] = ["not", "-%"];
const BIT_BINARY: [&str; 3] = ["and", "or", "xor"];
const FIELD_BINARY: [&str; 3] = ["+", "*", "/"];
const FIELD_UNARY: [&str; 2] = ["inv", "sqrt"];

static STAGE_RUN: LazyLock<PathBuf> = LazyLock::new(|| match env::var_os("HEKA_STAGE_RUN") {
    Some(path) => PathBuf::from(path),
    None => panic!("HEKA_STAGE_RUN must name `stage-run`, the Lean run of the staged graph"),
});

#[derive(Clone, Copy, PartialEq, Eq)]
enum Ty {
    Word(u32),
    Field(u32),
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Ty::Word(1) => f.write_str("bit"),
            Ty::Word(width) => write!(f, "u{width}"),
            Ty::Field(bits) => write!(f, "gf{bits}"),
        }
    }
}

#[derive(Clone, Copy)]
enum Literal {
    Bare,
    Typed,
}

#[derive(Clone, Copy)]
struct Var {
    ty: Ty,
    param: bool,
    index: usize,
}

impl fmt::Display for Var {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.param {
            true => write!(f, "x{}", self.index),
            false => write!(f, "v{}", self.index),
        }
    }
}

struct Draw<'a>(&'a [u8]);

impl Draw<'_> {
    fn byte(&mut self) -> u8 {
        match self.0.split_first() {
            Some((&byte, rest)) => {
                self.0 = rest;
                byte
            }
            None => 0,
        }
    }

    fn below(&mut self, bound: usize) -> usize {
        usize::from(self.byte()) % bound
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())]
    }

    fn number(&mut self, bits: u32) -> u128 {
        let max = match bits {
            128 => u128::MAX,
            _ => (1 << bits) - 1,
        };

        match self.below(4) {
            0 => 0,
            1 => 1,
            2 => max,
            _ => {
                let mut number = 0u128;
                for _ in 0..bits.div_ceil(8) {
                    number = number << 8 | u128::from(self.byte());
                }

                number & max
            }
        }
    }
}

fuzz_target!(|bytes: &[u8]| {
    let mut draw = Draw(bytes);
    let mut source = String::new();

    let Ok(params) = circuit(&mut draw, &mut source) else {
        return;
    };

    let vectors: Vec<Vec<String>> = (0..3)
        .map(|_| params.iter().map(|&ty| input(&mut draw, ty)).collect())
        .collect();

    let mut sources = SourceMap::default();
    let Ok(file) = sources.load("fuzz/case.hk", source.as_bytes().to_vec()) else {
        return;
    };

    let Ok(mut interp) = Interpreter::new(Limits::default()) else {
        return;
    };

    if interp.load(&sources, file).is_err() {
        return;
    }

    let Ok(assembly) = interp.assemble(&sources, CIRCUIT, &[]) else {
        return;
    };

    let mut cases = Vec::with_capacity(vectors.len());
    for (at, texts) in vectors.iter().enumerate() {
        let mut inputs = Vec::with_capacity(texts.len());
        for (index, text) in texts.iter().enumerate() {
            let name = format!("fuzz vector {at}, input {index}");
            let Ok(file) = sources.load(&name, text.as_bytes().to_vec()) else {
                return;
            };

            let Ok(value) = interp.load(&sources, file) else {
                return;
            };

            inputs.push(value);
        }

        let vector = Vector {
            data: format!("[{}]", texts.join(", ")),
            inputs,
        };

        match test::case(&mut interp, &sources, &assembly, CIRCUIT, &[], vector, None) {
            Ok(case) => cases.push(case),
            Err(_) => return,
        }
    }

    if let Err(message) = test::fourth_way(&interp, &sources, &assembly, &cases, &STAGE_RUN) {
        let staged = match assembly.staged().render(&interp, &sources) {
            Ok(text) => text,
            Err(diagnostic) => diagnostic.message,
        };

        panic!("{message}in the circuit\n{source}\nstaged as\n{staged}");
    }
});

fn circuit(draw: &mut Draw<'_>, out: &mut String) -> Result<Vec<Ty>, fmt::Error> {
    let mut vars = Vec::new();
    let mut params = Vec::new();

    out.push_str("(ns fuzz.case)\n\n(defcircuit c [");

    for index in 0..1 + draw.below(3) {
        let ty = match draw.below(2) {
            0 => Ty::Word(draw.pick(&WIDTHS)),
            _ => Ty::Field(draw.pick(&TOWERS)),
        };

        let kind = match draw.below(4) {
            0 => "public",
            _ => "secret",
        };

        if index > 0 {
            out.push(' ');
        }

        write!(out, "^:{kind} ^{ty} x{index}")?;

        params.push(ty);
        vars.push(Var {
            ty,
            param: true,
            index,
        });
    }

    out.push_str("]\n  (let [");

    for index in 0..1 + draw.below(8) {
        if index > 0 {
            out.push_str("\n        ");
        }

        write!(out, "v{index} ")?;

        let ty = expr(draw, &vars, out)?;

        vars.push(Var {
            ty,
            param: false,
            index,
        });
    }

    out.push(']');

    for var in &vars {
        if !var.param && var.ty == Ty::Word(1) && draw.below(4) == 0 {
            write!(out, "\n    (assert {var})")?;
        }
    }

    let last = vars[vars.len() - 1];
    write!(out, "\n    (publish {last})")?;

    for var in &vars {
        if !var.param && draw.below(3) == 0 {
            write!(out, "\n    (publish {var})")?;
        }
    }

    out.push_str("))\n");

    Ok(params)
}

fn expr(draw: &mut Draw<'_>, vars: &[Var], out: &mut String) -> Result<Ty, fmt::Error> {
    let x = vars[draw.below(vars.len())];
    match x.ty {
        Ty::Word(1) => bit_expr(draw, vars, x, out),
        Ty::Word(width) => word_expr(draw, vars, x, width, out),
        Ty::Field(bits) => field_expr(draw, vars, x, bits, out),
    }
}

fn bit_expr(draw: &mut Draw<'_>, vars: &[Var], x: Var, out: &mut String) -> Result<Ty, fmt::Error> {
    match draw.below(4) {
        0 => {
            write!(out, "({} {x} ", draw.pick(&BIT_BINARY))?;
            operand(draw, vars, x.ty, Literal::Bare, out)?;
            out.push(')');

            Ok(x.ty)
        }
        1 => {
            write!(out, "(not {x})")?;

            Ok(x.ty)
        }
        2 => {
            let arm = vars[draw.below(vars.len())];
            write!(out, "(if {x} {arm} ")?;
            operand(draw, vars, arm.ty, Literal::Typed, out)?;
            out.push(')');

            Ok(arm.ty)
        }
        _ => {
            write!(out, "(as u8 {x})")?;

            Ok(Ty::Word(8))
        }
    }
}

fn word_expr(
    draw: &mut Draw<'_>,
    vars: &[Var],
    x: Var,
    width: u32,
    out: &mut String,
) -> Result<Ty, fmt::Error> {
    match draw.below(8) {
        0 => {
            write!(out, "({} {x} ", draw.pick(&WORD_BINARY))?;
            operand(draw, vars, x.ty, Literal::Bare, out)?;
            out.push(')');

            Ok(x.ty)
        }
        1 => {
            write!(out, "({} {x} ", draw.pick(&WORD_COMPARE))?;
            operand(draw, vars, x.ty, Literal::Bare, out)?;
            out.push(')');

            Ok(Ty::Word(1))
        }
        2 => {
            write!(out, "({} {x})", draw.pick(&WORD_UNARY))?;

            Ok(x.ty)
        }
        3 => {
            let amount = draw.below(width as usize);
            write!(out, "({} {x} {amount})", draw.pick(&WORD_SHIFT))?;

            Ok(x.ty)
        }
        4 => {
            let at = draw.below(width as usize);
            write!(out, "(bit {x} {at})")?;

            Ok(Ty::Word(1))
        }
        5 => {
            let wider = WIDTHS
                .iter()
                .copied()
                .filter(|&wide| wide > width)
                .collect::<Vec<_>>();

            let ty = match (wider.is_empty(), draw.below(2)) {
                (false, 0) => Ty::Word(draw.pick(&wider)),
                _ => Ty::Field(width),
            };

            write!(out, "(as {ty} {x})")?;

            Ok(ty)
        }
        6 => {
            let narrow = WIDTHS[1..]
                .iter()
                .copied()
                .filter(|&len| len < width)
                .collect::<Vec<_>>();

            let Some(&len) = narrow.get(draw.below(narrow.len().max(1))) else {
                write!(out, "(not {x})")?;

                return Ok(x.ty);
            };

            let from = draw.below((width - len + 1) as usize);
            write!(out, "(slice {x} {from} {})", from + len as usize)?;

            Ok(Ty::Word(len))
        }
        _ => looped(draw, vars, x, &WORD_BINARY[..3], out),
    }
}

fn field_expr(
    draw: &mut Draw<'_>,
    vars: &[Var],
    x: Var,
    bits: u32,
    out: &mut String,
) -> Result<Ty, fmt::Error> {
    match draw.below(6) {
        0 => {
            write!(out, "({} {x} ", draw.pick(&FIELD_BINARY))?;
            operand(draw, vars, x.ty, Literal::Bare, out)?;
            out.push(')');

            Ok(x.ty)
        }
        1 => {
            write!(out, "({} {x})", draw.pick(&FIELD_UNARY))?;

            Ok(x.ty)
        }
        2 => {
            write!(out, "(= {x} ")?;
            operand(draw, vars, x.ty, Literal::Bare, out)?;
            out.push(')');

            Ok(Ty::Word(1))
        }
        3 => {
            let at = draw.below(bits as usize);
            write!(out, "(bit {x} {at})")?;

            Ok(Ty::Word(1))
        }
        4 => {
            let wider = TOWERS
                .iter()
                .copied()
                .filter(|&wide| wide > bits)
                .collect::<Vec<_>>();

            let ty = match (wider.is_empty(), bits <= 64, draw.below(2)) {
                (false, _, 0) | (false, false, _) => Ty::Field(draw.pick(&wider)),
                (_, true, _) => Ty::Word(bits),
                (true, false, _) => x.ty,
            };

            match ty == x.ty {
                true => write!(out, "{x}")?,
                false => write!(out, "(as {ty} {x})")?,
            }

            Ok(ty)
        }
        _ => looped(draw, vars, x, &FIELD_BINARY[..2], out),
    }
}

fn looped(
    draw: &mut Draw<'_>,
    vars: &[Var],
    x: Var,
    ops: &[&str],
    out: &mut String,
) -> Result<Ty, fmt::Error> {
    let trip = 1 + draw.below(4);
    let op = draw.pick(ops);

    write!(
        out,
        "(loop [i 0, a {x}] (if (< i {trip}) (recur (inc i) ({op} a "
    )?;
    operand(draw, vars, x.ty, Literal::Bare, out)?;
    out.push_str(")) a))");

    Ok(x.ty)
}

fn operand(
    draw: &mut Draw<'_>,
    vars: &[Var],
    ty: Ty,
    literal: Literal,
    out: &mut String,
) -> fmt::Result {
    let same = vars.iter().filter(|var| var.ty == ty).count();

    if same > 0 && draw.below(3) > 0 {
        let pick = draw.below(same);
        let var = vars.iter().filter(|var| var.ty == ty).nth(pick);

        if let Some(var) = var {
            return write!(out, "{var}");
        }
    }

    match (ty, literal) {
        (Ty::Word(1), _) => out.push_str(if draw.below(2) == 0 { "false" } else { "true" }),
        (Ty::Word(width), Literal::Bare) => write!(out, "{}", draw.number(width))?,
        (Ty::Word(width), Literal::Typed) => write!(out, "(as {ty} {})", draw.number(width))?,
        (Ty::Field(bits), _) => out.push_str(&element(draw, bits)),
    }

    Ok(())
}

fn input(draw: &mut Draw<'_>, ty: Ty) -> String {
    match ty {
        Ty::Word(width) => draw.number(width).to_string(),
        Ty::Field(bits) => element(draw, bits),
    }
}

fn element(draw: &mut Draw<'_>, bits: u32) -> String {
    match bits {
        256 => format!(
            "(as gf256 [(as gf128 {}) (as gf128 {})])",
            draw.number(128),
            draw.number(128)
        ),
        _ => format!("(as gf{bits} {})", draw.number(bits)),
    }
}
