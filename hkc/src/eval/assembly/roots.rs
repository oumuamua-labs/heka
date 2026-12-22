// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::ops::Range;

use heka_rt::field::{self, Limbs, Tower};
use heka_rt::kernel::Cell;
use heka_rt::plan::Columns;
use heka_rt::shape::range;

use crate::eval::check::{EffectKind, Protocol};
use crate::eval::fault::{Error, Result};
use crate::eval::layout::fault::LayoutFault;
use crate::eval::layout::{Gate, Lives, Start, entry_fault, form};
use crate::eval::prim::{self, Entry, Faces, Gating, Need, Out, Roots, Trace};
use crate::eval::stage::Constant;
use crate::eval::term::{Arg, Op, Scalar, TermId};
use crate::source::Span;

use super::fault::AssemblyFault;
use super::{Assembly, Demand, Kind, Written, tower, width};

/// Tower coordinates of `X`, generator of `gf256` over `gf128`,
/// which weights the high half of each `gf256` value read whole.
const X: Limbs = [0, 1];

#[derive(Clone, Copy)]
enum Row {
    This,
    Next,
}

struct Writer<'w, B: Trace> {
    assembly: &'w Assembly,
    table: usize,
    backend: &'w mut B,
    written: &'w mut Vec<Written>,
    first: u32,
    words: Vec<Option<B::Expr>>,
    spans: Vec<(u32, u32)>,
    bits: Vec<B::Expr>,
    out: Out<B::Expr>,
    operands: Vec<(Option<B::Expr>, usize, usize)>,
    scratch: Vec<B::Expr>,
    cells: Vec<B::Expr>,
    packing: Vec<B::Expr>,
}

impl<B: Trace> Writer<'_, B> {
    fn node(&mut self, node: u32) -> Result<()> {
        let assembly = self.assembly;
        let layout = &assembly.layout;
        let data = &layout.schedule().staged().nodes()[node as usize];

        if let Op::Column(column) = data.op {
            let fixed = assembly.placed.fixed[column as usize];
            let hot = assembly.placed.hot[column as usize].1;

            match (fixed.word, fixed.bits.1, hot) {
                (None, 0, 1..) => self.marked(node, column),
                _ => self.present(node, fixed),
            }

            return Ok(());
        }

        if layout.asserted(node) {
            return Ok(());
        }

        let defined = match (layout.entry(node), data.op) {
            (Some(entry), _) => self.entry(node, entry)?,
            (None, Op::Gather) => self.gather(node)?,
            (None, Op::Commit) => self.commit(node)?,
            _ => false,
        };

        if !layout.commits(node) {
            if defined {
                self.hand(node);
            }

            return Ok(());
        }

        let columns = assembly.placed.values[node as usize];

        self.present(node, columns);

        if defined {
            self.define(node, columns)?;
        }

        self.carry(node, columns);

        Ok(())
    }

    fn present(&mut self, node: u32, columns: Columns) {
        let local = (node - self.first) as usize;
        let start = self.bits.len() as u32;

        let (first, count) = columns.bits;
        for bit in first..first + count {
            let expr = self.backend.col(bit as usize);
            self.bits.push(expr);
        }

        let ty = self.assembly.layout.schedule().staged().nodes()[node as usize].ty;

        self.spans[local] = (start, count);
        self.words[local] = columns.word.map(|word| self.whole(word, ty, Row::This));
    }

    fn marked(&mut self, node: u32, column: u32) {
        let assembly = self.assembly;
        let ty = assembly.layout.schedule().staged().columns()[column as usize].ty;
        let hot = assembly.placed.hot[column as usize];
        let values = assembly.layout.one_hot(column);
        let need = assembly.layout.need(node);

        let local = (node - self.first) as usize;
        let start = self.bits.len() as u32;

        if need.word {
            self.packing.clear();

            for (k, &raw) in values.iter().enumerate() {
                if raw == [0, 0] {
                    continue;
                }

                let on = self.backend.col((hot.0 + k as u32) as usize);
                let term = self.backend.scale(tower(ty, raw), on);

                self.packing.push(term);
            }

            let word = match self.packing.as_slice() {
                [] => self.backend.constant([0, 0]),
                terms => self.backend.sum(terms),
            };

            self.words[local] = Some(word);
        }

        if need.bits {
            for bit in 0..width(ty) {
                self.packing.clear();

                for (k, &raw) in values.iter().enumerate() {
                    if field::bits(tower(ty, raw), bit, 1) == 1 {
                        let on = self.backend.col((hot.0 + k as u32) as usize);
                        self.packing.push(on);
                    }
                }

                let sum = match self.packing.as_slice() {
                    [] => self.backend.constant([0, 0]),
                    [one] => *one,
                    terms => self.backend.sum(terms),
                };

                self.bits.push(sum);
            }
        }

        self.spans[local] = (start, self.bits.len() as u32 - start);
    }

    fn hand(&mut self, node: u32) {
        let local = (node - self.first) as usize;
        let start = self.bits.len() as u32;

        self.bits.extend_from_slice(&self.out.bits);

        self.words[local] = self.out.word;
        self.spans[local] = (start, self.out.bits.len() as u32);
    }

    fn entry(&mut self, node: u32, entry: Entry) -> Result<bool> {
        let assembly = self.assembly;
        let layout = &assembly.layout;
        let staged = layout.schedule().staged();
        let data = &staged.nodes()[node as usize];
        let op = form(data.op);

        let refused = || Error::from(LayoutFault::Faces(op)).at(data.span);

        let args = staged.args()[range(data.args)]
            .get(..entry.operands())
            .ok_or_else(refused)?;

        self.operands.clear();
        self.scratch.clear();

        for (at, &arg) in args.iter().enumerate() {
            let start = self.scratch.len();
            let word = match arg {
                Arg::Term(term) => {
                    let local = term.index() - self.first as usize;

                    self.scratch
                        .extend_from_slice(&self.bits[range(self.spans[local])]);

                    self.words[local]
                }
                Arg::Const(index) => {
                    let value = staged.consts()[index as usize];
                    let width = match value {
                        Constant::Word(word) => u16::from(word.width()),
                        Constant::Field(field) => field.tower().bits() as u16,
                        Constant::Int(_) => entry.operand_width(at),
                    };

                    let coordinates = value.coordinates();
                    for k in 0..u32::from(width) {
                        let bit = self.backend.constant([field::bits(coordinates, k, 1), 0]);
                        self.scratch.push(bit);
                    }

                    Some(self.backend.constant(coordinates))
                }
            };

            self.operands
                .push((word, start, self.scratch.len() - start));
        }

        let commits = layout.commits(node);
        let shared = commits && entry.result_cell() && !layout.crosses(node);
        let cells = assembly.placed.cells[node as usize];

        self.cells.clear();

        let mut bit = cells.bits.0;
        for group in entry.kernel().cells() {
            match group {
                Cell::Bits(count) => {
                    for _ in 0..count {
                        let cell = self.backend.col(bit as usize);
                        self.cells.push(cell);

                        bit += 1;
                    }
                }
                Cell::Field(_) if shared => {
                    let value =
                        self.word(assembly.placed.values[node as usize], data.ty, Row::This);
                    self.cells.push(value);
                }
                Cell::Field(tower) => {
                    let column = cells.field.ok_or_else(refused)?;
                    let cell = self.whole(column, Scalar::Field(tower), Row::This);

                    self.cells.push(cell);
                }
            }
        }

        let gates = layout.selection().nodes[node as usize];

        let gate = match gates.check {
            Gate::Always => Gating::Always,
            Gate::Never => Gating::Never,
            Gate::Bit(selector) => Gating::Bit(self.gate(selector)),
        };

        let need = match commits {
            true if shared => Need::default(),
            true => Need {
                word: true,
                bits: false,
            },
            false => layout.need(node),
        };

        let label = assembly.label(Kind::Entry(op), Some(data.span), self.table);
        let first = self.backend.roots();

        let faces: Vec<Faces<'_, B::Expr>> = self
            .operands
            .iter()
            .map(|&(word, start, count)| Faces {
                word,
                bits: &self.scratch[start..start + count],
            })
            .collect();

        let checks = entry
            .constrain(
                self.backend,
                Roots { label, gate },
                &faces,
                &self.cells,
                need,
                &mut self.out,
            )
            .map_err(|refusal| Error::from(entry_fault(op, refusal)).at(data.span))?;

        let end = self.backend.roots();

        let (kind, demand) = (Kind::Entry(op), Demand::Node(node));
        let source = (Some(data.span), label);

        self.record(kind, demand, source, Gate::Always, first..end - checks);
        self.record(kind, demand, source, gates.check, end - checks..end);

        Ok(!shared)
    }

    fn gather(&mut self, node: u32) -> Result<bool> {
        let assembly = self.assembly;
        let layout = &assembly.layout;
        let staged = layout.schedule().staged();
        let data = &staged.nodes()[node as usize];

        let unplaced = || Error::from(AssemblyFault::Unplaced("nth")).at(data.span);

        let args = &staged.args()[range(data.args)];

        let (Some(&Arg::Term(index)), Some(elements)) = (args.first(), args.get(1..)) else {
            return Err(unplaced());
        };

        let Op::Column(column) = staged.nodes()[index.index()].op else {
            return Err(unplaced());
        };

        let hot = assembly.placed.hot[column as usize];
        let marked = layout.one_hot(column);
        let base = *elements.first().ok_or_else(unplaced)?;

        let element = |value: Limbs| {
            let at = match value {
                [low, 0] => usize::try_from(low).ok(),
                _ => None,
            };

            at.and_then(|at| elements.get(at).copied())
                .ok_or_else(unplaced)
        };

        let need = match layout.commits(node) {
            true => Need {
                word: true,
                bits: false,
            },
            false => layout.need(node),
        };

        self.out.word = None;

        self.out.bits.clear();

        if need.word {
            let first = self.arg_word(base, "nth", data.span)?;

            let mut sum = first;
            for (k, &value) in marked.iter().enumerate() {
                let word = self.arg_word(element(value)?, "nth", data.span)?;
                let picked = self.pick(hot.0 + k as u32, word, first);

                sum = self.backend.add(sum, picked);
            }

            self.out.word = Some(sum);
        }

        if need.bits {
            for bit in 0..width(data.ty) {
                let first = self.arg_bit(base, bit, "nth", data.span)?;

                let mut sum = first;
                for (k, &value) in marked.iter().enumerate() {
                    let element = self.arg_bit(element(value)?, bit, "nth", data.span)?;
                    let picked = self.pick(hot.0 + k as u32, element, first);

                    sum = self.backend.add(sum, picked);
                }

                self.out.bits.push(sum);
            }
        }

        Ok(true)
    }

    fn commit(&mut self, node: u32) -> Result<bool> {
        let staged = self.assembly.layout.schedule().staged();
        let data = &staged.nodes()[node as usize];

        let unplaced = || Error::from(AssemblyFault::Unplaced("commit")).at(data.span);

        let value = *staged.args()[range(data.args)]
            .first()
            .ok_or_else(unplaced)?;

        let word = self.arg_word(value, "commit", data.span)?;

        self.out.word = Some(word);

        self.out.bits.clear();

        Ok(true)
    }

    fn define(&mut self, node: u32, columns: Columns) -> Result<()> {
        let assembly = self.assembly;
        let data = &assembly.layout.schedule().staged().nodes()[node as usize];
        let gate = assembly.layout.selection().nodes[node as usize].define;

        if gate == Gate::Never {
            return Ok(());
        }

        let Some(defined) = self.out.word else {
            return Err(Error::from(LayoutFault::Faces(form(data.op))).at(data.span));
        };

        let value = self.word(columns, data.ty, Row::This);
        let tie = self.backend.add(value, defined);

        self.hold(Kind::Define, Demand::Node(node), Some(data.span), gate, tie);

        Ok(())
    }

    fn carry(&mut self, node: u32, columns: Columns) {
        let assembly = self.assembly;
        let data = &assembly.layout.schedule().staged().nodes()[node as usize];
        let (span, ty) = (Some(data.span), data.ty);
        let gates = assembly.layout.selection().nodes[node as usize];

        if gates.copy != Gate::Never {
            let now = self.word(columns, ty, Row::This);
            let next = self.word(columns, ty, Row::Next);
            let copy = self.backend.add(next, now);

            self.hold(Kind::Copy, Demand::Node(node), span, gates.copy, copy);
        }

        if gates.live == Lives::Gate(Gate::Always) {
            return;
        }

        let value = self.word(columns, ty, Row::This);

        let pin = match gates.live {
            Lives::Gate(Gate::Bit(selector)) => {
                let off = self.off(selector);

                self.backend.mul(off, value)
            }
            Lives::Either {
                first,
                second,
                disjoint: true,
            } => {
                let first = self.off(first);
                let second = self.gate(second);
                let off = self.backend.add(first, second);

                self.backend.mul(off, value)
            }
            Lives::Either {
                first,
                second,
                disjoint: false,
            } => {
                let first = self.off(first);
                let second = self.off(second);
                let off = self.backend.mul(first, second);

                self.backend.mul(off, value)
            }
            Lives::Gate(_) => value,
        };

        self.root(
            Kind::Pin(gates.live),
            Demand::Node(node),
            span,
            Gate::Always,
            pin,
        );
    }

    fn packed(&mut self) {
        let assembly = self.assembly;
        let sheet = &assembly.sheets[self.table];
        let nodes = assembly.layout.schedule().staged().nodes();

        for &(node, column) in &assembly.placed.packs[range(sheet.packs)] {
            let bits = assembly.placed.values[node as usize].bits;

            let packed = self.packed_word(bits, Row::This);
            let whole = self.whole(column, nodes[node as usize].ty, Row::This);
            let root = self.backend.add(whole, packed);

            self.root(
                Kind::Packed,
                Demand::Node(node),
                Some(nodes[node as usize].span),
                Gate::Always,
                root,
            );
        }

        for (at, &bits) in assembly.placed.tails[range(sheet.tails)].iter().enumerate() {
            let (tail, demand) = (self.packed_word(bits, Row::This), Demand::Tail(at as u32));
            self.root(Kind::Tail, demand, None, Gate::Always, tail);
        }
    }

    fn loops(&mut self) -> Result<()> {
        let assembly = self.assembly;
        let layout = &assembly.layout;
        let staged = layout.schedule().staged();
        let selection = layout.selection();

        for at in range(staged.tables()[self.table].loops) {
            let looped = &staged.loops()[at];
            let states = &staged.states()[range(looped.states)];

            for (offset, path) in staged.paths()[range(looped.paths)].iter().enumerate() {
                let gate = selection.paths[looped.paths.0 as usize + offset];
                let nexts = &staged.args()[range(path.next)];

                for (state, &next) in states.iter().zip(nexts) {
                    self.transition(state.node, offset as u32, next, gate, looped.span)?;
                }
            }

            let opening = selection.openings[at];

            if opening == Gate::Never {
                continue;
            }

            for (offset, state) in states.iter().enumerate() {
                if selection.starts[looped.states.0 as usize + offset] != Start::Seed {
                    continue;
                }

                let columns = assembly.placed.values[state.node as usize];
                let ty = staged.nodes()[state.node as usize].ty;

                let value = self.word(columns, ty, Row::This);
                let start = self.arg_word(state.start, "loop", looped.span)?;
                let seed = self.backend.add(value, start);

                self.hold(
                    Kind::Seed,
                    Demand::Start(state.node),
                    Some(looped.span),
                    opening,
                    seed,
                );
            }
        }

        Ok(())
    }

    fn transition(
        &mut self,
        state: u32,
        path: u32,
        next: Arg,
        gate: Gate,
        span: Span,
    ) -> Result<()> {
        if gate == Gate::Never {
            return Ok(());
        }

        let demand = Demand::Step { state, path };
        let assembly = self.assembly;
        let layout = &assembly.layout;
        let columns = assembly.placed.values[state as usize];

        let bits = match next {
            Arg::Term(term) => {
                let value = term.index() as u32;
                let (first, count) = self.spans[term.index() - self.first as usize];
                let heavy = !layout.commits(value) && layout.degree(value) > 1;

                (heavy && count > 0 && count == columns.bits.1).then_some(first)
            }
            Arg::Const(_) => None,
        };

        let Some(first) = bits else {
            let ty = layout.schedule().staged().nodes()[state as usize].ty;

            let state = self.word(columns, ty, Row::Next);
            let value = self.arg_word(next, "recur", span)?;
            let root = self.backend.add(state, value);

            self.hold(Kind::Transition, demand, Some(span), gate, root);

            return Ok(());
        };

        let label = assembly.label(Kind::Transition, Some(span), self.table);
        let start = self.backend.roots();

        for k in 0..columns.bits.1 {
            let state = self.backend.next((columns.bits.0 + k) as usize);
            let value = self.bits[(first + k) as usize];
            let root = self.backend.add(state, value);

            if let Some(held) = self.gated(gate, root) {
                self.backend.constrain(label, held);
            }
        }

        self.record(
            Kind::Transition,
            demand,
            (Some(span), label),
            gate,
            start..self.backend.roots(),
        );

        Ok(())
    }

    fn effects(&mut self) -> Result<()> {
        let assembly = self.assembly;
        let layout = &assembly.layout;
        let staged = layout.schedule().staged();
        let effects = staged.tables()[self.table].effects;

        for (offset, effect) in staged.effects()[range(effects)].iter().enumerate() {
            let gate = layout.selection().effects[effects.0 as usize + offset];

            if !matches!(effect.kind, EffectKind::Assert) || gate == Gate::Never {
                continue;
            }

            let Some(&arg) = staged.args()[range(effect.args)].first() else {
                return Err(Error::from(LayoutFault::Miscount("assert")).at(effect.span));
            };

            let (kind, root) = match arg {
                Arg::Term(term) if layout.asserted(term.index() as u32) => {
                    let operands = &staged.args()[range(staged.nodes()[term.index()].args)];

                    let (Some(&x), Some(&y)) = (operands.first(), operands.get(1)) else {
                        return Err(Error::from(LayoutFault::Miscount("assert=")).at(effect.span));
                    };

                    let x = self.arg_word(x, "assert=", effect.span)?;
                    let y = self.arg_word(y, "assert=", effect.span)?;

                    (Kind::AssertEqual, self.backend.add(x, y))
                }
                _ => {
                    let bit = self.arg_word(arg, "assert", effect.span)?;
                    let one = self.backend.constant([1, 0]);

                    (Kind::Assert, self.backend.add(one, bit))
                }
            };

            let demand = Demand::Effect(effects.0 + offset as u32);

            self.hold(kind, demand, Some(effect.span), gate, root);
        }

        Ok(())
    }

    fn ports(&mut self) -> Result<()> {
        let assembly = self.assembly;
        let layout = &assembly.layout;
        let staged = layout.schedule().staged();

        for at in range(staged.tables()[self.table].calls) {
            let call = &staged.calls()[at];

            if staged.tables()[call.table as usize].protocol != Protocol::Pair {
                continue;
            }

            let args = &staged.args()[range(call.args)];

            if args.len() != call.results.1 as usize {
                return Err(Error::from(LayoutFault::Miscount("call")).at(call.span));
            }

            let gate = layout.selection().calls[at];

            for (k, (&arg, node)) in args.iter().zip(range(call.results)).enumerate() {
                let value = self.arg_word(arg, "call", call.span)?;
                let result = Arg::Term(TermId::new(node as u32));
                let port = self.arg_word(result, "call", call.span)?;
                let tie = self.backend.add(port, value);

                let demand = Demand::Port {
                    call: at as u32,
                    at: k as u32,
                };

                self.hold(Kind::Port, demand, Some(call.span), gate, tie);
            }
        }

        Ok(())
    }

    fn ties(&mut self) -> Result<()> {
        let assembly = self.assembly;
        let layout = &assembly.layout;
        let staged = layout.schedule().staged();
        let nodes = range(staged.tables()[self.table].nodes);

        for &(stream, k, gate) in &layout.selection().ties {
            if !nodes.contains(&(stream as usize)) || gate == Gate::Never {
                continue;
            }

            let data = &staged.nodes()[stream as usize];

            let Some(&element) = staged.args()[range(data.args)].get(k as usize) else {
                return Err(Error::from(LayoutFault::Miscount("nth")).at(data.span));
            };

            let value = self.word(assembly.placed.values[stream as usize], data.ty, Row::This);
            let element = self.arg_word(element, "nth", data.span)?;
            let tie = self.backend.add(value, element);

            let demand = Demand::Element { stream, element: k };

            self.hold(Kind::Tie, demand, Some(data.span), gate, tie);
        }

        Ok(())
    }

    fn word(&mut self, columns: Columns, ty: Scalar, row: Row) -> B::Expr {
        match columns.word {
            Some(word) => self.whole(word, ty, row),
            None => self.packed_word(columns.bits, row),
        }
    }

    fn whole(&mut self, column: u32, ty: Scalar, row: Row) -> B::Expr {
        let low = self.cell(column, row);
        match ty {
            Scalar::Field(Tower::B256) => {
                let high = self.cell(column + 1, row);
                let high = self.backend.scale(X, high);

                self.backend.add(low, high)
            }
            _ => low,
        }
    }

    fn packed_word(&mut self, (first, count): (u32, u32), row: Row) -> B::Expr {
        self.packing.clear();

        for bit in first..first + count {
            let expr = self.cell(bit, row);
            self.packing.push(expr);
        }

        prim::word_of(
            self.backend,
            Faces {
                word: None,
                bits: &self.packing,
            },
        )
    }

    fn cell(&mut self, column: u32, row: Row) -> B::Expr {
        match row {
            Row::This => self.backend.col(column as usize),
            Row::Next => self.backend.next(column as usize),
        }
    }

    fn arg_word(&mut self, arg: Arg, reader: &'static str, span: Span) -> Result<B::Expr> {
        let term = match arg {
            Arg::Term(term) => term,
            Arg::Const(index) => {
                let value = self.assembly.layout.schedule().staged().consts()[index as usize];
                return Ok(self.backend.constant(value.coordinates()));
            }
        };

        let local = term.index() - self.first as usize;
        let (first, count) = self.spans[local];

        match (self.words[local], count) {
            (Some(word), _) => Ok(word),
            (None, 0) => Err(Error::from(AssemblyFault::Unplaced(reader)).at(span)),
            (None, _) => Ok(prim::word_of(
                self.backend,
                Faces {
                    word: None,
                    bits: &self.bits[range((first, count))],
                },
            )),
        }
    }

    fn arg_bit(&mut self, arg: Arg, bit: u32, reader: &'static str, span: Span) -> Result<B::Expr> {
        let term = match arg {
            Arg::Term(term) => term,
            Arg::Const(index) => {
                let value = self.assembly.layout.schedule().staged().consts()[index as usize];
                return Ok(self
                    .backend
                    .constant([field::bits(value.coordinates(), bit, 1), 0]));
            }
        };

        let (first, count) = self.spans[term.index() - self.first as usize];

        match bit < count {
            true => Ok(self.bits[(first + bit) as usize]),
            false => Err(Error::from(AssemblyFault::Unplaced(reader)).at(span)),
        }
    }

    fn pick(&mut self, column: u32, element: B::Expr, first: B::Expr) -> B::Expr {
        let on = self.backend.col(column as usize);
        let diff = self.backend.add(element, first);

        self.backend.mul(on, diff)
    }

    fn gate(&mut self, selector: u32) -> B::Expr {
        let column = self.assembly.placed.gates[selector as usize];

        self.backend.col(column as usize)
    }

    fn off(&mut self, selector: u32) -> B::Expr {
        let one = self.backend.constant([1, 0]);
        let on = self.gate(selector);

        self.backend.add(one, on)
    }

    fn gated(&mut self, gate: Gate, x: B::Expr) -> Option<B::Expr> {
        match gate {
            Gate::Never => None,
            Gate::Always => Some(x),
            Gate::Bit(selector) => {
                let on = self.gate(selector);

                Some(self.backend.mul(on, x))
            }
        }
    }

    fn hold(&mut self, kind: Kind, demand: Demand, span: Option<Span>, gate: Gate, x: B::Expr) {
        if let Some(held) = self.gated(gate, x) {
            self.root(kind, demand, span, gate, held);
        }
    }

    fn root(&mut self, kind: Kind, demand: Demand, span: Option<Span>, gate: Gate, x: B::Expr) {
        let label = self.assembly.label(kind, span, self.table);
        let first = self.backend.roots();

        self.backend.constrain(label, x);
        self.record(
            kind,
            demand,
            (span, label),
            gate,
            first..self.backend.roots(),
        );
    }

    fn record(
        &mut self,
        kind: Kind,
        demand: Demand,
        (span, label): (Option<Span>, &'static str),
        gate: Gate,
        roots: Range<usize>,
    ) {
        self.written.push(Written {
            kind,
            demand,
            span,
            label,
            gate,
            roots: (roots.start as u32, roots.len() as u32),
        });
    }
}

/// Writes every root of table `table` into `backend`, each group
/// of roots recorded in `written` with its kind, source and gate.
pub(super) fn write<B: Trace>(
    assembly: &Assembly,
    table: usize,
    backend: &mut B,
    written: &mut Vec<Written>,
) -> Result<()> {
    let nodes = assembly.layout.schedule().staged().tables()[table].nodes;

    let mut writer = Writer {
        assembly,
        table,
        backend,
        written,
        first: nodes.0,
        words: vec![None; nodes.1 as usize],
        spans: vec![(0, 0); nodes.1 as usize],
        bits: Vec::new(),
        out: Out::default(),
        operands: Vec::new(),
        scratch: Vec::new(),
        cells: Vec::new(),
        packing: Vec::new(),
    };

    for node in range(nodes) {
        writer.node(node as u32)?;
    }

    writer.packed();
    writer.loops()?;
    writer.effects()?;
    writer.ports()?;

    writer.ties()
}
