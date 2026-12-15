// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fmt::{self, Write as _};
use std::ops::Range;

use heka_rt::field::Tower;
use heka_rt::shape::{Shape, Store, range};

use crate::diag::Diagnostic;
use crate::source::{FileId, SourceMap, Span};
use crate::syntax::forest::{Datum, Forest, Kind};
use crate::syntax::reader;

use crate::eval::builtins;
use crate::eval::check::{EffectKind, Protocol};
use crate::eval::data;
use crate::eval::fault;
use crate::eval::native::LINKED;
use crate::eval::term::{Arg, Op, Phase, Scalar, Seed, SeedKind, TermId};
use crate::eval::types::uint_name;
use crate::eval::value::{Field, Repr, Static, Value, Word};
use crate::eval::{Interpreter, VarId};

use super::{
    Call, Column, Constant, Effect, Loop, Node, Path, Rows, Staged, State, Strided, Table,
};

const OPS: [Op; 8] = [
    Op::Placeholder,
    Op::State,
    Op::Hint,
    Op::Select,
    Op::Stream,
    Op::Gather,
    Op::Commit,
    Op::Recurred,
];

const SEEDS: [SeedKind; 7] = [
    SeedKind::Secret,
    SeedKind::Public,
    SeedKind::State,
    SeedKind::Counter,
    SeedKind::Hint,
    SeedKind::Argument,
    SeedKind::Returned,
];

const EFFECTS: [EffectKind; 2] = [EffectKind::Assert, EffectKind::Publish];
const PROTOCOLS: [Protocol; 2] = [Protocol::Args, Protocol::Pair];
const PHASES: [Phase; 3] = [Phase::Static, Phase::Fixed, Phase::Witness];
const TOWERS: [Tower; 6] = [
    Tower::B8,
    Tower::B16,
    Tower::B32,
    Tower::B64,
    Tower::B128,
    Tower::B256,
];

const WIDTHS: [u8; 5] = [1, 8, 16, 32, 64];

const VERSION: u128 = 1;

/// The records of the staged graph after its header, one per line.
struct Text<'a> {
    staged: &'a Staged,
    interp: &'a Interpreter,
    files: &'a [FileId],
}

impl Text<'_> {
    fn column(&self, f: &mut fmt::Formatter<'_>, column: &Column) -> fmt::Result {
        let staged = self.staged;

        f.write_str("[:column ")?;
        scalar(f, column.ty)?;
        write!(f, " {} ", column.owner)?;

        let (store, runs, rows) = (&staged.store, &staged.runs, &staged.rows);
        shape(f, column.shape, column.ty, (store, runs, rows))?;

        f.write_str("]\n")
    }

    fn table(&self, f: &mut fmt::Formatter<'_>, table: &Table) -> fmt::Result {
        let staged = self.staged;
        let var = self.interp.var(table.var);
        let names = &self.interp.forest;

        let mount = match table.mounted {
            true => " :mount",
            false => "",
        };

        write!(
            f,
            "[:table {}/{} :{}{mount}",
            names.name(var.ns),
            names.name(var.name),
            protocol_word(table.protocol)
        )?;

        if let Some(at) = table.native {
            write!(f, " :native {}", LINKED[at as usize].path)?;
        }

        f.write_str("]\n")?;

        for at in range(table.nodes) {
            self.node(f, at, &staged.nodes[at])?;
        }

        for looped in &staged.loops[range(table.loops)] {
            self.looped(f, looped)?;
        }

        for call in &staged.calls[range(table.calls)] {
            write!(f, "[:call {} ", call.table)?;
            self.operands(f, call.args)?;
            write!(f, " [{} {}] ", call.results.0, call.results.1)?;
            optional(f, call.owner)?;
            f.write_char(' ')?;
            write!(f, "{}", call.selector)?;
            f.write_char(' ')?;
            self.span(f, call.span)?;
            f.write_str("]\n")?;
        }

        for effect in &staged.effects[range(table.effects)] {
            write!(f, "[:effect :{} ", effect_word(effect.kind))?;
            self.operands(f, effect.args)?;
            f.write_char(' ')?;
            optional(f, effect.owner)?;
            f.write_char(' ')?;
            write!(f, "{} {} ", effect.selector, effect.at)?;
            self.span(f, effect.span)?;
            f.write_char(' ')?;
            optional(f, effect.ty)?;
            f.write_str("]\n")?;
        }

        let (first, end) = (table.nodes.0, table.nodes.0 + table.nodes.1);

        let from = staged.guards.partition_point(|&(node, _)| node < first);
        let to = staged.guards.partition_point(|&(node, _)| node < end);

        for &(node, guard) in &staged.guards[from..to] {
            write!(f, "[:guard {node} ")?;
            write!(f, "{guard}")?;
            f.write_str("]\n")?;
        }

        let from = staged.strided.partition_point(|&(node, _)| node < first);
        let to = staged.strided.partition_point(|&(node, _)| node < end);

        for &(node, tape) in &staged.strided[from..to] {
            writeln!(
                f,
                "[:tape {node} {} {} {} {}]",
                tape.first, tape.base, tape.stride, tape.count
            )?;
        }

        if table.results.1 > 0 {
            f.write_str("[:results ")?;
            self.operands(f, table.results)?;
            f.write_str("]\n")?;
        }

        Ok(())
    }

    fn node(&self, f: &mut fmt::Formatter<'_>, at: usize, node: &Node) -> fmt::Result {
        write!(f, "[{at} ")?;

        match node.op {
            Op::Prim(name) => write!(f, "({} {name})", op_word(node.op))?,
            Op::Input(index) | Op::Returned(index) | Op::Column(index) => {
                write!(f, "({} {index})", op_word(node.op))?;
            }
            op => f.write_str(op_word(op))?,
        }

        f.write_char(' ')?;
        scalar(f, node.ty)?;
        write!(f, " :{} ", node.phase.word())?;
        self.operands(f, node.args)?;
        f.write_char(' ')?;
        self.span(f, node.span)?;
        write!(f, " [:{} ", seed_word(node.seed.kind))?;

        match node.seed.name {
            Some(name) => f.write_str(self.interp.forest.name(name))?,
            None => f.write_str("nil")?,
        }

        f.write_char(' ')?;
        self.span(f, node.seed.span)?;

        f.write_str("]]\n")
    }

    fn looped(&self, f: &mut fmt::Formatter<'_>, looped: &Loop) -> fmt::Result {
        let staged = self.staged;

        write!(f, "[:loop [{} {}] ", looped.nodes.0, looped.nodes.1)?;

        optional(f, looped.parent)?;
        f.write_char(' ')?;
        write!(f, "{}", looped.rows)?;
        write!(f, " {} {} ", looped.trip, looped.runs)?;
        self.span(f, looped.span)?;
        f.write_str(" [")?;

        for (at, state) in staged.states[range(looped.states)].iter().enumerate() {
            if at > 0 {
                f.write_char(' ')?;
            }

            write!(f, "[{} ", state.node)?;
            operand(f, state.start)?;
            f.write_char(']')?;
        }

        f.write_str("] [")?;

        for (at, path) in staged.paths[range(looped.paths)].iter().enumerate() {
            if at > 0 {
                f.write_char(' ')?;
            }

            f.write_char('[')?;
            write!(f, "{}", path.selector)?;
            f.write_char(' ')?;
            self.operands(f, path.next)?;
            f.write_char(']')?;
        }

        f.write_str("] ")?;
        self.operands(f, looped.exit)?;

        f.write_str("]\n")
    }

    fn operands(&self, f: &mut fmt::Formatter<'_>, args: (u32, u32)) -> fmt::Result {
        f.write_char('[')?;

        for (at, &arg) in self.staged.args[range(args)].iter().enumerate() {
            if at > 0 {
                f.write_char(' ')?;
            }

            operand(f, arg)?;
        }

        f.write_char(']')
    }

    fn span(&self, f: &mut fmt::Formatter<'_>, span: Span) -> fmt::Result {
        let file = self
            .files
            .iter()
            .position(|&file| file == span.file)
            .ok_or(fmt::Error)?;

        write!(f, "[{file} {} {}]", span.start, span.end)
    }
}

impl fmt::Display for Text<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for column in &self.staged.columns {
            self.column(f, column)?;
        }

        for (at, column) in self.staged.columns.iter().enumerate() {
            if column.reads != Rows::Every {
                writeln!(f, "[:reads {at} {}]", column.reads)?;
            }
        }

        for table in &self.staged.tables {
            self.table(f, table)?;
        }

        Ok(())
    }
}

type Count = fn(&Staged) -> usize;

/// Decodes the records of the shown staged graph into
/// the arena, pushing every list in the order the records
/// name its items, which is the order staging pushed them in.
struct Reading<'a> {
    interp: &'a mut Interpreter,
    sources: &'a SourceMap,
    forest: &'a Forest,
    files: Vec<FileId>,
    staged: Staged,
    table: Option<Table>,
    answered: bool,
    forward: Vec<(Datum, u32, Count)>,
}

impl<'a> Reading<'a> {
    fn form(&mut self, form: Datum) -> Result<(), Diagnostic> {
        let tag = match self
            .vector(form)?
            .first()
            .map(|&item| self.forest.kind(item))
        {
            Some(Kind::Int(_)) => return self.node(form),
            Some(Kind::Keyword(tag)) => self.forest.name(tag),
            _ => return Err(self.expected(form, "node or tagged record")),
        };

        match tag {
            "files" => self.header(form),
            "consts" => self.consts(form),
            "column" => self.column(form),
            "reads" => self.reads(form),
            "table" => self.table(form),
            "loop" => self.looped(form),
            "call" => self.call(form),
            "effect" => self.effect(form),
            "guard" => self.guard(form),
            "tape" => self.tape(form),
            "results" => self.results(form),
            _ => Err(self.expected(form, "record of staged graph")),
        }
    }

    fn version(&self, form: Datum) -> Result<(), Diagnostic> {
        let first = || self.expected(form, &format!("`[:version {VERSION}]` first"));

        let [tag, number] = self.tuple(form).map_err(|_| first())?;

        match (self.keyword(tag), self.int(number)) {
            (Ok("version"), Ok(VERSION)) => Ok(()),
            (Ok("version"), Ok(other)) => Err(Diagnostic::error(
                Some(self.forest.span(number)),
                format!("staged text of version {other}, where this hkc reads version {VERSION}"),
            )),
            _ => Err(first()),
        }
    }

    fn header(&mut self, form: Datum) -> Result<(), Diagnostic> {
        let [_, names] = self.tuple(form)?;

        for &name in self.vector(names)? {
            let Kind::Str(text) = self.forest.kind(name) else {
                return Err(self.expected(name, "file name"));
            };

            let text = self.forest.text(text);

            let file = self.sources.labeled(text).ok_or_else(|| {
                let span = self.forest.span(name);

                Diagnostic::error(
                    Some(span),
                    format!("source file `{text}` must be loaded exactly once"),
                )
            })?;

            self.files.push(file);
        }

        Ok(())
    }

    fn consts(&mut self, form: Datum) -> Result<(), Diagnostic> {
        let [_, consts] = self.tuple(form)?;

        for &constant in self.vector(consts)? {
            let constant = self.constant(constant)?;

            self.staged.consts.push(constant);
        }

        Ok(())
    }

    fn column(&mut self, form: Datum) -> Result<(), Diagnostic> {
        let [_, ty, owner, datum] = self.tuple(form)?;

        let (ty, bits) = match self.scalar(ty)? {
            Scalar::Word(width) => (Scalar::Word(width), u32::from(width)),
            Scalar::Field(tower) => (Scalar::Field(tower), tower.bits()),
            Scalar::Int(_) => return Err(self.expected(ty, "word or field type")),
        };

        let owner = self.forward_ref(owner, |staged| staged.loops.len())?;

        let shape = match self.list(datum)? {
            ("cadence", &[stride, count, origin, values]) => Shape::Cadence {
                stride: self.index(stride)?,
                count: self.index(count)?,
                origin: self.index(origin)?,
                values: self.values(values, ty, bits)?,
            },
            ("segments", &[segments, values]) => {
                let first = self.staged.runs.len() as u32;
                for &segment in self.vector(segments)? {
                    let [origin, count] = self.tuple(segment)?;
                    let run = (self.index(origin)?, self.index(count)?);

                    self.staged.runs.push(run);
                }

                Shape::Segments {
                    runs: (first, self.staged.runs.len() as u32 - first),
                    values: self.values(values, ty, bits)?,
                }
            }
            ("sparse", &[sparse, values]) => {
                let first = self.staged.rows.len() as u32;

                for &row in self.vector(sparse)? {
                    let row = self.index(row)?;

                    self.staged.rows.push(row);
                }

                Shape::Sparse {
                    rows: (first, self.staged.rows.len() as u32 - first),
                    values: self.values(values, ty, bits)?,
                }
            }
            ("dense", &[values]) => Shape::Dense(self.values(values, ty, bits)?),
            _ => return Err(self.expected(datum, "column shape")),
        };

        if !shape.well_formed(&self.staged.runs, &self.staged.rows) {
            return Err(self.expected(datum, "well-formed column shape"));
        }

        self.staged.columns.push(Column {
            ty,
            owner,
            shape,
            reads: Rows::Every,
        });

        Ok(())
    }

    fn reads(&mut self, form: Datum) -> Result<(), Diagnostic> {
        let [_, column, rows] = self.tuple(form)?;

        let at = self.index_in(column, 0..self.staged.columns.len(), "index of column")? as usize;

        if self.staged.columns[at].reads != Rows::Every {
            return Err(self.expected(column, "column read on its rows once"));
        }

        let reads = self.rows(rows)?;
        let owner = self.staged.columns[at].owner;

        let marks = match reads {
            Rows::Every => false,
            Rows::Never => true,
            Rows::Marked(k) => {
                let marker = self.staged.columns[k as usize];

                matches!(marker.ty, Scalar::Word(1)) && marker.owner == owner
            }
        };

        if !marks {
            return Err(self.expected(rows, "`:never` or `(marked k)` of bit column in its loop"));
        }

        self.staged.columns[at].reads = reads;

        Ok(())
    }

    fn table(&mut self, form: Datum) -> Result<(), Diagnostic> {
        let (var, protocol, mounted, native) = match *self.vector(form)? {
            [_, var, protocol] => (var, protocol, false, None),
            [_, var, protocol, mount] => match self.keyword(mount)? {
                "mount" => (var, protocol, true, None),
                _ => return Err(self.expected(mount, "`:mount`")),
            },
            [_, var, protocol, key, path] => match self.keyword(key)? {
                "native" => {
                    let name = self.symbol(path)?;
                    let at = LINKED
                        .iter()
                        .position(|linked| linked.path == name)
                        .ok_or_else(|| self.expected(path, "Rust path of a native hkc links"))?;

                    (var, protocol, false, Some(at as u16))
                }
                _ => return Err(self.expected(key, "`:native` and its Rust path")),
            },
            _ => return Err(self.expected(form, "record of its parts")),
        };

        let var = self.var(var)?;
        let word = self.keyword(protocol)?;

        let protocol = PROTOCOLS
            .into_iter()
            .find(|&protocol| protocol_word(protocol) == word)
            .ok_or_else(|| self.expected(protocol, "`:args` or `:pair`"))?;

        self.close();

        let staged = &self.staged;

        self.table = Some(Table {
            var,
            protocol,
            mounted,
            nodes: (staged.nodes.len() as u32, 0),
            loops: (staged.loops.len() as u32, 0),
            calls: (staged.calls.len() as u32, 0),
            effects: (staged.effects.len() as u32, 0),
            results: (0, 0),
            native,
        });

        self.answered = false;

        Ok(())
    }

    fn node(&mut self, form: Datum) -> Result<(), Diagnostic> {
        self.within(form)?;

        let [at, op, ty, phase, args, span, seed] = self.tuple(form)?;

        if self.index(at)? as usize != self.staged.nodes.len() {
            return Err(self.expected(at, "index of the next node"));
        }

        let node = Node {
            op: self.op(op)?,
            ty: self.scalar(ty)?,
            phase: self.phase(phase)?,
            args: self.operands(args)?,
            span: self.span(span)?,
            seed: self.seed(seed)?,
        };

        self.staged.nodes.push(node);

        Ok(())
    }

    fn looped(&mut self, form: Datum) -> Result<(), Diagnostic> {
        self.within(form)?;

        let [
            _,
            nodes,
            parent,
            rows,
            trip,
            runs,
            span,
            states,
            paths,
            exit,
        ] = self.tuple(form)?;

        let parent = self.table_loop(parent, "loop of its table read before it")?;

        let first_state = self.staged.states.len() as u32;

        for &state in self.vector(states)? {
            let [node, start] = self.tuple(state)?;

            let state = State {
                node: self.index_in(node, self.nodes(), "node of its table read before it")?,
                start: self.operand(start)?,
            };

            self.staged.states.push(state);
        }

        let first_path = self.staged.paths.len() as u32;

        for &path in self.vector(paths)? {
            let [selector, next] = self.tuple(path)?;

            let path = Path {
                selector: self.rows(selector)?,
                next: self.operands(next)?,
            };

            self.staged.paths.push(path);
        }

        let looped = Loop {
            span: self.span(span)?,
            nodes: self.node_run(nodes)?,
            parent,
            rows: self.rows(rows)?,
            trip: self.index(trip)?,
            runs: self.index(runs)?,
            states: (first_state, self.staged.states.len() as u32 - first_state),
            paths: (first_path, self.staged.paths.len() as u32 - first_path),
            exit: self.operands(exit)?,
        };

        self.staged.loops.push(looped);

        Ok(())
    }

    fn call(&mut self, form: Datum) -> Result<(), Diagnostic> {
        self.within(form)?;

        let [_, table, args, results, owner, selector, span] = self.tuple(form)?;

        let call = Call {
            table: self.forward_ref(table, |staged| staged.tables.len())?,
            args: self.operands(args)?,
            results: self.node_run(results)?,
            owner: self.table_loop(owner, "loop of its table")?,
            selector: self.rows(selector)?,
            span: self.span(span)?,
        };

        self.staged.calls.push(call);

        Ok(())
    }

    fn effect(&mut self, form: Datum) -> Result<(), Diagnostic> {
        self.within(form)?;

        let [_, kind, args, owner, selector, at, span, ty] = self.tuple(form)?;
        let word = self.keyword(kind)?;

        let kind = EFFECTS
            .into_iter()
            .find(|&kind| effect_word(kind) == word)
            .ok_or_else(|| self.expected(kind, "`:assert` or `:publish`"))?;

        let nodes = self.nodes();

        let effect = Effect {
            kind,
            args: self.operands(args)?,
            owner: self.table_loop(owner, "loop of its table")?,
            selector: self.rows(selector)?,
            at: self.index_in(
                at,
                nodes.start..nodes.end + 1,
                "node of its table or its end",
            )?,
            span: self.span(span)?,
            ty: match self.forest.kind(ty) {
                Kind::Nil => None,
                _ => Some(self.index(ty)?),
            },
        };

        self.staged.effects.push(effect);

        Ok(())
    }

    fn guard(&mut self, form: Datum) -> Result<(), Diagnostic> {
        self.within(form)?;

        let [_, node, rows] = self.tuple(form)?;

        let at = self.index_in(node, self.nodes(), "node of its table read before it")?;

        if self
            .staged
            .guards
            .last()
            .is_some_and(|&(last, _)| last >= at)
        {
            return Err(self.expected(node, "node past the last guarded one"));
        }

        let guard = (at, self.rows(rows)?);

        self.staged.guards.push(guard);

        Ok(())
    }

    fn tape(&mut self, form: Datum) -> Result<(), Diagnostic> {
        self.within(form)?;

        let [_, node, first, base, stride, count] = self.tuple(form)?;

        let at = self.index_in(node, self.nodes(), "node of its table read before it")?;

        if self
            .staged
            .strided
            .last()
            .is_some_and(|&(last, _)| last >= at)
        {
            return Err(self.expected(node, "node past the last strided one"));
        }

        let stream = self.staged.nodes[at as usize];

        if stream.op != Op::Stream || stream.args.1 > 0 {
            return Err(self.expected(node, "stream of no element nodes"));
        }

        let tape = Strided {
            first: self.index(first)?,
            base: self.index(base)?,
            stride: self.step(stride)?,
            count: self.index(count)?,
        };

        if tape.stride == 0 || tape.count == 0 {
            return Err(self.expected(form, "tape of one slot or more, one apart or more"));
        }

        self.staged.strided.push((at, tape));

        Ok(())
    }

    fn results(&mut self, form: Datum) -> Result<(), Diagnostic> {
        self.within(form)?;

        if self.answered {
            return Err(self.expected(form, "one results record per table"));
        }

        let [_, leaves] = self.tuple(form)?;
        let results = self.operands(leaves)?;

        if let Some(table) = &mut self.table {
            table.results = results;
        }

        self.answered = true;

        Ok(())
    }

    fn close(&mut self) {
        let Some(mut table) = self.table.take() else {
            return;
        };

        let staged = &mut self.staged;

        table.nodes.1 = staged.nodes.len() as u32 - table.nodes.0;
        table.loops.1 = staged.loops.len() as u32 - table.loops.0;
        table.calls.1 = staged.calls.len() as u32 - table.calls.0;
        table.effects.1 = staged.effects.len() as u32 - table.effects.0;

        staged.tables.push(table);
    }

    fn within(&self, form: Datum) -> Result<(), Diagnostic> {
        match self.table {
            Some(_) => Ok(()),
            None => Err(self.expected(form, "table before its records")),
        }
    }

    fn operands(&mut self, datum: Datum) -> Result<(u32, u32), Diagnostic> {
        let start = self.staged.args.len() as u32;
        for &arg in self.vector(datum)? {
            let arg = self.operand(arg)?;
            self.staged.args.push(arg);
        }

        Ok((start, self.staged.args.len() as u32 - start))
    }

    fn operand(&self, datum: Datum) -> Result<Arg, Diagnostic> {
        match self.forest.kind(datum) {
            Kind::Int(_) => self
                .index_in(datum, self.nodes(), "node of its table read before it")
                .map(|node| Arg::Term(TermId::new(node))),
            Kind::List(_) => match self.list(datum)? {
                ("c", &[at]) => self
                    .index_in(at, 0..self.staged.consts.len(), "index of constant")
                    .map(Arg::Const),
                _ => Err(self.expected(datum, "node or `(c k)`")),
            },
            _ => Err(self.expected(datum, "node or `(c k)`")),
        }
    }

    fn values(&mut self, datum: Datum, ty: Scalar, bits: u32) -> Result<(u32, u32), Diagnostic> {
        let start = self.staged.store.len(ty.pack());
        for &item in self.vector(datum)? {
            let value = match ty {
                Scalar::Field(Tower::B256) => match self.vector(item)? {
                    &[low, high] => [self.int(low)?, self.int(high)?],
                    _ => return Err(self.expected(item, "`[low high]` pair of limbs")),
                },
                _ => [self.int(item)?, 0],
            };

            if bits < 128 && value[0] >> bits != 0 {
                return Err(self.expected(item, "value its type holds"));
            }

            let stored = match ty {
                Scalar::Field(tower) => Field::from_coordinates(tower, value).flat(),
                _ => value,
            };

            self.staged.store.push(ty.pack(), stored);
        }

        Ok((start, self.staged.store.len(ty.pack()) - start))
    }

    fn constant(&self, datum: Datum) -> Result<Constant, Diagnostic> {
        match self.forest.kind(datum) {
            Kind::Int(int) if int.negative() => Err(self.expected(datum, "constant from 0")),
            Kind::Int(int) => Ok(Constant::Int(Static::new(false, int.magnitude()))),
            Kind::Bool(bit) => Ok(Constant::Word(Word::new(1, u64::from(bit)))),
            Kind::List(_) => {
                let ("as", &[ty, bits]) = self.list(datum)? else {
                    return Err(self.expected(datum, "constant"));
                };

                let constant = match (self.scalar(ty)?, self.forest.kind(bits)) {
                    (Scalar::Field(Tower::B256), Kind::Vector(_)) => {
                        let coordinates = self.halves(bits)?;

                        Some(Constant::Field(Field::from_coordinates(
                            Tower::B256,
                            coordinates,
                        )))
                    }
                    (scalar, _) => {
                        let bits = Static::new(false, self.int(bits)?);
                        match scalar {
                            Scalar::Word(width) => {
                                Word::from_static(width, bits).map(Constant::Word)
                            }
                            Scalar::Field(tower) => {
                                Field::from_static(tower, bits).map(Constant::Field)
                            }
                            Scalar::Int(_) => None,
                        }
                    }
                };

                constant.ok_or_else(|| self.expected(datum, "constant its type holds"))
            }
            _ => Err(self.expected(datum, "constant")),
        }
    }

    fn halves(&self, datum: Datum) -> Result<[u128; 2], Diagnostic> {
        let &[low, high] = self.vector(datum)? else {
            return Err(self.expected(datum, "`[low high]` pair of gf128 halves"));
        };

        let mut halves = [0; 2];
        for (half, datum) in halves.iter_mut().zip([low, high]) {
            *half = match self.constant(datum)? {
                Constant::Field(field) if field.tower() == Tower::B128 => field.coordinates()[0],
                _ => return Err(self.expected(datum, "gf128 half")),
            };
        }

        Ok(halves)
    }

    fn op(&mut self, datum: Datum) -> Result<Op, Diagnostic> {
        match self.forest.kind(datum) {
            Kind::Symbol(sym) => {
                let word = self.forest.name(sym);

                OPS.into_iter()
                    .find(|&op| op_word(op) == word)
                    .ok_or_else(|| self.expected(datum, "operation"))
            }
            Kind::List(_) => match self.list(datum)? {
                ("prim", &[name]) => builtins::prim(self.symbol(name)?)
                    .map(Op::Prim)
                    .ok_or_else(|| self.expected(name, "builtin name or `bit`")),
                ("input", &[slot]) => self.index(slot).map(Op::Input),
                ("returned", &[call]) => self
                    .forward_ref(call, |staged| staged.calls.len())
                    .map(Op::Returned),
                ("column", &[column]) => self
                    .index_in(column, 0..self.staged.columns.len(), "index of column")
                    .map(Op::Column),
                _ => Err(self.expected(datum, "operation")),
            },
            _ => Err(self.expected(datum, "operation")),
        }
    }

    fn scalar(&self, datum: Datum) -> Result<Scalar, Diagnostic> {
        match self.forest.kind(datum) {
            Kind::Symbol(sym) => {
                let name = self.forest.name(sym);

                let field = TOWERS
                    .into_iter()
                    .find(|tower| tower.name() == name)
                    .map(Scalar::Field);

                let word = || {
                    WIDTHS
                        .into_iter()
                        .find(|&width| uint_name(width) == name)
                        .map(Scalar::Word)
                };

                field
                    .or_else(word)
                    .ok_or_else(|| self.expected(datum, "type"))
            }
            Kind::List(_) => match self.list(datum)? {
                ("u", &[width]) => u8::try_from(self.int(width)?)
                    .ok()
                    .filter(|width| (1..=64).contains(width))
                    .map(Scalar::Word)
                    .ok_or_else(|| self.expected(width, "width from 1 to 64")),
                ("integer", &[var]) => Ok(Scalar::Int(self.index(var)?)),
                _ => Err(self.expected(datum, "type")),
            },
            _ => Err(self.expected(datum, "type")),
        }
    }

    fn phase(&self, datum: Datum) -> Result<Phase, Diagnostic> {
        let word = self.keyword(datum)?;

        PHASES
            .into_iter()
            .find(|phase| phase.word() == word)
            .ok_or_else(|| self.expected(datum, "`:static`, `:fixed` or `:witness`"))
    }

    fn rows(&self, datum: Datum) -> Result<Rows, Diagnostic> {
        let rows = match self.forest.kind(datum) {
            Kind::Keyword(key) => match self.forest.name(key) {
                "every" => Some(Rows::Every),
                "never" => Some(Rows::Never),
                _ => None,
            },
            Kind::List(_) => match self.list(datum)? {
                ("marked", &[column]) => {
                    let columns = 0..self.staged.columns.len();

                    Some(Rows::Marked(self.index_in(
                        column,
                        columns,
                        "index of column",
                    )?))
                }
                _ => None,
            },
            _ => None,
        };

        rows.ok_or_else(|| self.expected(datum, "`:every`, `:never` or `(marked k)`"))
    }

    fn span(&self, datum: Datum) -> Result<Span, Diagnostic> {
        let [file, start, end] = self.tuple(datum)?;

        let file = self
            .files
            .get(self.index(file)? as usize)
            .copied()
            .ok_or_else(|| self.expected(file, "index of file in the header"))?;

        Ok(Span {
            file,
            start: self.index(start)?,
            end: self.index(end)?,
        })
    }

    fn seed(&mut self, datum: Datum) -> Result<Seed, Diagnostic> {
        let [kind, name, span] = self.tuple(datum)?;
        let word = self.keyword(kind)?;

        let kind = SEEDS
            .into_iter()
            .find(|&kind| seed_word(kind) == word)
            .ok_or_else(|| self.expected(kind, "seed kind"))?;

        let name = match self.forest.kind(name) {
            Kind::Nil => None,
            Kind::Symbol(sym) => {
                let interned = self.interp.intern(self.forest.name(sym));

                Some(interned.map_err(|_| self.expected(name, "name the interpreter holds"))?)
            }
            _ => return Err(self.expected(name, "name or nil")),
        };

        Ok(Seed {
            kind,
            name,
            span: self.span(span)?,
        })
    }

    fn var(&mut self, datum: Datum) -> Result<VarId, Diagnostic> {
        let name = self.symbol(datum)?;

        let Some((ns, local)) = name.split_once('/') else {
            return Err(self.expected(datum, "qualified var"));
        };

        let interp = &mut *self.interp;

        let var = match (interp.intern(ns), interp.intern(local)) {
            (Ok(ns), Ok(local)) => interp
                .namespace(ns)
                .and_then(|index| interp.namespaces[index].vars.get(&local).copied()),
            _ => None,
        };

        var.ok_or_else(|| self.expected(datum, "var the interpreter holds"))
    }

    fn tuple<const N: usize>(&self, datum: Datum) -> Result<[Datum; N], Diagnostic> {
        let items = self.vector(datum)?;

        <[Datum; N]>::try_from(items).map_err(|_| self.expected(datum, "record of its parts"))
    }

    fn vector(&self, datum: Datum) -> Result<&'a [Datum], Diagnostic> {
        match self.forest.kind(datum) {
            Kind::Vector(items) => Ok(self.forest.items(items)),
            _ => Err(self.expected(datum, "vector")),
        }
    }

    fn list(&self, datum: Datum) -> Result<(&'a str, &'a [Datum]), Diagnostic> {
        let Kind::List(items) = self.forest.kind(datum) else {
            return Err(self.expected(datum, "list"));
        };

        match self.forest.items(items).split_first() {
            Some((&head, rest)) => Ok((self.symbol(head)?, rest)),
            None => Err(self.expected(datum, "list with head")),
        }
    }

    fn int(&self, datum: Datum) -> Result<u128, Diagnostic> {
        match self.forest.kind(datum) {
            Kind::Int(int) if !int.negative() => Ok(int.magnitude()),
            _ => Err(self.expected(datum, "natural number")),
        }
    }

    fn index(&self, datum: Datum) -> Result<u32, Diagnostic> {
        u32::try_from(self.int(datum)?).map_err(|_| self.expected(datum, "index"))
    }

    fn step(&self, datum: Datum) -> Result<i32, Diagnostic> {
        let step = match self.forest.kind(datum) {
            Kind::Int(int) => {
                i32::try_from(int.magnitude())
                    .ok()
                    .map(|step| match int.negative() {
                        true => -step,
                        false => step,
                    })
            }
            _ => None,
        };

        step.ok_or_else(|| self.expected(datum, "step of 32 bits"))
    }

    fn index_in(&self, datum: Datum, within: Range<usize>, what: &str) -> Result<u32, Diagnostic> {
        let index = self.index(datum)?;
        match within.contains(&(index as usize)) {
            true => Ok(index),
            false => Err(self.expected(datum, what)),
        }
    }

    fn forward_ref(&mut self, datum: Datum, count: Count) -> Result<u32, Diagnostic> {
        let index = self.index(datum)?;
        self.forward.push((datum, index, count));

        Ok(index)
    }

    fn nodes(&self) -> Range<usize> {
        self.table.map_or(0, |table| table.nodes.0 as usize)..self.staged.nodes.len()
    }

    fn table_loop(&self, datum: Datum, what: &str) -> Result<Option<u32>, Diagnostic> {
        match self.forest.kind(datum) {
            Kind::Nil => Ok(None),
            _ => {
                let first = self.table.map_or(0, |table| table.loops.0 as usize);

                self.index_in(datum, first..self.staged.loops.len(), what)
                    .map(Some)
            }
        }
    }

    fn node_run(&self, datum: Datum) -> Result<(u32, u32), Diagnostic> {
        let [first, count] = self.tuple(datum)?;
        let (first, count) = (self.index(first)?, self.index(count)?);
        let nodes = self.nodes();

        match nodes.start <= first as usize && first as usize + count as usize <= nodes.end {
            true => Ok((first, count)),
            false => Err(self.expected(datum, "nodes of its table")),
        }
    }

    fn symbol(&self, datum: Datum) -> Result<&'a str, Diagnostic> {
        match self.forest.kind(datum) {
            Kind::Symbol(sym) => Ok(self.forest.name(sym)),
            _ => Err(self.expected(datum, "symbol")),
        }
    }

    fn keyword(&self, datum: Datum) -> Result<&'a str, Diagnostic> {
        match self.forest.kind(datum) {
            Kind::Keyword(key) => Ok(self.forest.name(key)),
            _ => Err(self.expected(datum, "keyword")),
        }
    }

    fn expected(&self, datum: Datum, what: &str) -> Diagnostic {
        Diagnostic::error(Some(self.forest.span(datum)), format!("expected {what}"))
    }
}

/// Shows `staged` as Heka data. The header names the source files spans
/// index and the constants operands index, one record per line follows.
pub(super) fn render(
    staged: &Staged,
    interp: &Interpreter,
    sources: &SourceMap,
) -> Result<String, Diagnostic> {
    let files = files(staged);
    let names = names(sources, &files)?;

    let consts = staged
        .consts
        .iter()
        .map(|&constant| value(constant))
        .collect();

    let consts = Value::vector(consts)
        .and_then(|consts| data::print(interp, &consts))
        .map_err(|error| fault::diagnostic(interp, error))?;

    let text = Text {
        staged,
        interp,
        files: &files,
    };

    Ok(format!(
        "[:version {VERSION}]\n[:files {names}]\n[:consts {consts}]\n{text}"
    ))
}

/// Reads back the staged graph `render` showed, with
/// spans in `sources` and vars and names in `interp`.
pub(super) fn read(
    interp: &mut Interpreter,
    sources: &mut SourceMap,
    text: &str,
) -> Result<Staged, Diagnostic> {
    let file = sources.load("staged", text.as_bytes().to_vec())?;

    let mut forest = Forest::default();
    let forms = reader::read(&mut forest, sources, file)?;

    let mut reading = Reading {
        interp,
        sources,
        forest: &forest,
        files: Vec::new(),
        staged: Staged::default(),
        table: None,
        answered: false,
        forward: Vec::new(),
    };

    let Some((&first, rest)) = forms.split_first() else {
        let span = Span {
            file,
            start: 0,
            end: 0,
        };

        return Err(Diagnostic::error(
            Some(span),
            format!("expected `[:version {VERSION}]` first"),
        ));
    };

    reading.version(first)?;

    for &form in rest {
        reading.form(form)?;
    }

    reading.close();

    for &(datum, index, count) in &reading.forward {
        if index as usize >= count(&reading.staged) {
            return Err(reading.expected(datum, "index of record in the text"));
        }
    }

    Ok(reading.staged)
}

/// Shows fixed shape `shape` of type `ty` as `render`
/// shows the shape of each column, which `read` reads back.
pub(in crate::eval) fn shape(
    f: &mut fmt::Formatter<'_>,
    shape: Shape,
    ty: Scalar,
    (store, runs, rows): (&Store, &[(u32, u32)], &[u32]),
) -> fmt::Result {
    match shape {
        Shape::Cadence {
            stride,
            count,
            origin,
            values,
        } => {
            write!(f, "(cadence {stride} {count} {origin} ")?;
            stored(f, store, ty, values)?;
        }
        Shape::Segments { runs: at, values } => {
            f.write_str("(segments [")?;

            for (at, &(origin, count)) in runs[range(at)].iter().enumerate() {
                if at > 0 {
                    f.write_char(' ')?;
                }

                write!(f, "[{origin} {count}]")?;
            }

            f.write_str("] ")?;
            stored(f, store, ty, values)?;
        }
        Shape::Sparse { rows: at, values } => {
            f.write_str("(sparse ")?;
            numbers(f, rows[range(at)].iter().map(|&row| u128::from(row)))?;
            f.write_char(' ')?;
            stored(f, store, ty, values)?;
        }
        Shape::Dense(values) => {
            f.write_str("(dense ")?;
            stored(f, store, ty, values)?;
        }
    }

    f.write_char(')')
}

fn files(staged: &Staged) -> Vec<FileId> {
    let spans = staged
        .nodes
        .iter()
        .flat_map(|node| [node.span, node.seed.span])
        .chain(staged.loops.iter().map(|looped| looped.span))
        .chain(staged.calls.iter().map(|call| call.span))
        .chain(staged.effects.iter().map(|effect| effect.span));

    let mut files = Vec::new();
    for span in spans {
        if !files.contains(&span.file) {
            files.push(span.file);
        }
    }

    files
}

fn names(sources: &SourceMap, files: &[FileId]) -> Result<String, Diagnostic> {
    let Some(&first) = files.first() else {
        return Ok(String::from("[]"));
    };

    let span = Span {
        file: first,
        start: 0,
        end: 0,
    };

    let mut forest = Forest::default();
    let mut names = Vec::with_capacity(files.len());

    for &file in files {
        let label = sources.label(file);
        let spelled = label
            .bytes()
            .all(|byte| (b' '..=b'~').contains(&byte) && byte != b'"' && byte != b'\\');

        if !spelled {
            return Err(Diagnostic::error(
                Some(Span {
                    file,
                    start: 0,
                    end: 0,
                }),
                format!(
                    "source file `{label}` must be named in printable ASCII without `\"` or `\\`, \
                     the names the staged graph's text holds"
                ),
            ));
        }

        names.push(forest.string(label, span)?);
    }

    let vector = forest.vector(&names, span)?;

    Ok(forest.display(vector).to_string())
}

fn scalar(f: &mut fmt::Formatter<'_>, ty: Scalar) -> fmt::Result {
    match ty {
        Scalar::Word(width) => f.write_str(&uint_name(width)),
        Scalar::Field(tower) => f.write_str(tower.name()),
        Scalar::Int(var) => write!(f, "(integer {var})"),
    }
}

fn operand(f: &mut fmt::Formatter<'_>, arg: Arg) -> fmt::Result {
    match arg {
        Arg::Term(node) => write!(f, "{}", node.index()),
        Arg::Const(at) => write!(f, "(c {at})"),
    }
}

fn optional(f: &mut fmt::Formatter<'_>, index: Option<u32>) -> fmt::Result {
    match index {
        Some(index) => write!(f, "{index}"),
        None => f.write_str("nil"),
    }
}

fn stored(
    f: &mut fmt::Formatter<'_>,
    store: &Store,
    ty: Scalar,
    (start, len): (u32, u32),
) -> fmt::Result {
    f.write_char('[')?;

    for at in start..start + len {
        if at > start {
            f.write_char(' ')?;
        }

        let value = match ty {
            Scalar::Field(tower) => Field::from_flat(tower, store.get(ty.pack(), at)).coordinates(),
            _ => store.get(ty.pack(), at),
        };

        match (ty, value) {
            (Scalar::Field(Tower::B256), [low, high]) => write!(f, "[{low} {high}]")?,
            (_, [value, _]) => write!(f, "{value}")?,
        }
    }

    f.write_char(']')
}

fn numbers(f: &mut fmt::Formatter<'_>, values: impl Iterator<Item = u128>) -> fmt::Result {
    f.write_char('[')?;

    for (at, value) in values.enumerate() {
        if at > 0 {
            f.write_char(' ')?;
        }

        write!(f, "{value}")?;
    }

    f.write_char(']')
}

fn value(constant: Constant) -> Value {
    match constant {
        Constant::Int(int) => Value(Repr::Int(int)),
        Constant::Word(word) => Value(Repr::Word(word)),
        Constant::Field(field) => Value(Repr::Field(field)),
    }
}

fn op_word(op: Op) -> &'static str {
    match op {
        Op::Placeholder => "placeholder",
        Op::Input(_) => "input",
        Op::State => "state",
        Op::Hint => "hint",
        Op::Prim(_) => "prim",
        Op::Select => "select",
        Op::Stream => "stream",
        Op::Gather => "gather",
        Op::Commit => "commit",
        Op::Recurred => "recurred",
        Op::Returned(_) => "returned",
        Op::Column(_) => "column",
    }
}

fn seed_word(kind: SeedKind) -> &'static str {
    match kind {
        SeedKind::Secret => "secret",
        SeedKind::Public => "public",
        SeedKind::State => "state",
        SeedKind::Counter => "counter",
        SeedKind::Hint => "hint",
        SeedKind::Argument => "argument",
        SeedKind::Returned => "returned",
    }
}

fn effect_word(kind: EffectKind) -> &'static str {
    match kind {
        EffectKind::Assert => "assert",
        EffectKind::Publish => "publish",
    }
}

fn protocol_word(protocol: Protocol) -> &'static str {
    match protocol {
        Protocol::Args => "args",
        Protocol::Pair => "pair",
    }
}
