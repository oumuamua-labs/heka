// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod bus;
mod roots;
mod text;

pub(super) mod rows;

pub use text::Text;

use std::collections::{HashMap, HashSet};
use std::iter;
use std::sync::{Mutex, OnceLock, PoisonError};

use hekate_core::errors;
use hekate_core::trace::{ColumnType, TraceCompatibleField};
use hekate_math::{Block128, HardwareField, PackableField, TowerField};
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::{Circuit, CircuitProgram, Col, Packed, PhysRange};
use hekate_program::constraint::builder::ConstraintSystem;
use hekate_program::constraint::{ConstraintAst, ConstraintExpr, ExprId};
use hekate_program::{CadenceSegment, FixedShape, ProgramInstance, ProgramWitness};

use super::check::EffectKind;
use super::fault::{self, Error, Fault, Result};
use super::layout::{BUDGET, Expansion, Gate, Holder, Layout, Storage};
use super::prim::Build;
use super::schedule::Height;
use super::stage::shape::{Settled, Shape, Store};
use super::stage::{Constant, Staged, range};
use super::term::{Arg, Op, Scalar, Seed, SeedKind, TermId};
use super::value::{Field, Value};
use super::{Interpreter, witness};
use crate::diag::Diagnostic;
use crate::source::{SourceMap, Span};

use bus::Buses;
use rows::Grid;

/// Constraint system and witness plan of every table of one layout.
/// Columns, fixed shapes, boundaries and public slots are data, and
/// each build writes the roots again through prim's `Trace` backend.
#[derive(Debug)]
pub struct Assembly {
    layout: Layout,
    params: Vec<(Value, Seed)>,
    sheets: Vec<Sheet>,
    placed: Placed,
    pins: Pins,
    buses: Buses,
    positions: HashMap<Span, String>,
    written: Vec<Written>,
    degrees: Vec<u32>,
}

impl Assembly {
    /// Shows every table with its roots, fixed columns,
    /// boundaries, public slots and bus endpoints as Heka data.
    pub fn render(&self) -> Text<'_> {
        Text { assembly: self }
    }

    /// Builds the main table's circuit program, each called
    /// table attached as chiplet with its own trace.
    ///
    /// # Errors
    /// hekate's refusal of one recorded table.
    pub fn build<F>(&self) -> errors::Result<CircuitProgram<F>>
    where
        F: TowerField + HardwareField + TraceCompatibleField + PackableField + 'static,
        <F as PackableField>::Packed: Copy + Send + Sync,
    {
        let mut main = self.circuit::<F>(0)?;
        for table in 1..self.sheets.len() {
            if self.sheets[table].grid.height.height == 0 {
                continue;
            }

            let program = self.circuit::<F>(table)?.compile()?;
            main.attach(ChipletDef::from_air(&program)?);
        }

        main.compile()
    }

    /// Fills every table's trace from the circuit's non-static `inputs`,
    /// as `run` takes them, and gives the instance of the public slots
    /// with the witness, its tables in the order `build` attaches them.
    ///
    /// # Errors
    /// Inputs other than the circuit's in count or type, or an internal fault.
    pub fn witness<F: TowerField>(
        &self,
        interp: &mut Interpreter,
        inputs: &[Value],
    ) -> core::result::Result<(ProgramInstance<F>, ProgramWitness<F>), Diagnostic> {
        witness::fill(self, interp, inputs).map_err(|error| fault::diagnostic(interp, error))
    }

    pub(super) fn layout(&self) -> &Layout {
        &self.layout
    }

    pub(super) fn params(&self) -> &[(Value, Seed)] {
        &self.params
    }

    pub(super) fn grid(&self, table: usize) -> &Grid {
        &self.sheets[table].grid
    }

    pub(super) fn values(&self, node: u32) -> Columns {
        self.placed.values[node as usize]
    }

    pub(super) fn cells(&self, node: u32) -> Cells {
        self.placed.cells[node as usize]
    }

    pub(super) fn places(&self, table: usize) -> &[Place] {
        &self.placed.places[range(self.sheets[table].places)]
    }

    pub(super) fn types(&self, table: usize) -> &[ColumnType] {
        &self.placed.types[range(self.sheets[table].types)]
    }

    pub(super) fn slots(&self, table: usize) -> &[(u32, u32)] {
        &self.pins.slots[range(self.sheets[table].slots)]
    }

    pub(super) fn on(&self, table: usize, gate: Gate, row: u32) -> bool {
        match gate {
            Gate::Always => true,
            Gate::Never => false,
            Gate::Bit(selector) => {
                let first = self.layout.selection().tables[table].0;
                let at = self.sheets[table].pins.0 + selector - first;

                self.pins.value(self.pins.shapes[at as usize], row) != 0
            }
        }
    }

    /// Reads the value fixed column `column` of table
    /// `table` holds on row `row`, as tower coordinates.
    pub(super) fn fixed(&self, table: usize, column: u32, row: u32) -> u128 {
        let staged = self.layout.schedule().staged();
        let fixed = staged.columns()[column as usize];
        let grid = &self.sheets[table].grid;
        let Height { block, blocks, .. } = grid.height;

        if row >= block * blocks {
            return 0;
        }

        match grid.iteration(fixed.owner, row % block) {
            Some(iteration) => tower(fixed.ty, staged.value(column, iteration)),
            None => 0,
        }
    }

    /// Calls `each` with every virtual column of table `table`
    /// fixed to a shape and the value the shape gives row `row`.
    pub(super) fn pinned(&self, table: usize, row: u32, each: &mut impl FnMut(u32, u128)) {
        for &pin in &self.pins.shapes[range(self.sheets[table].pins)] {
            each(pin.column, self.pins.value(pin, row));
        }
    }

    fn sheet(&mut self, interp: &Interpreter, table: usize) -> Result<()> {
        let Self {
            layout,
            sheets,
            placed,
            pins,
            ..
        } = self;

        let schedule = layout.schedule();
        let staged = schedule.staged();
        let data = &staged.tables()[table];

        let publish = staged.effects()[range(data.effects)]
            .iter()
            .find(|effect| matches!(effect.kind, EffectKind::Publish));

        if let (true, Some(effect)) = (table > 0, publish) {
            let fault = Fault::Form(
                "publish",
                "the circuit's body, outside every table function",
            );
            return Err(Error::from(fault).at(effect.span));
        }

        let grid = Grid::new(schedule, table);

        let shapes = pins.shapes.len();
        let bounds = pins.bounds.len();
        let slots = pins.slots.len();
        let packs = placed.packs.len();
        let tails = placed.tails.len();
        let zeros = placed.zeros.len();
        let places = placed.places.len();
        let types = placed.types.len();

        replay(layout, table, placed)?;
        fix(layout, table, &grid, placed, pins, zeros)?;
        bound(layout, table, &grid, placed, pins);

        if table == 0 {
            publish_slots(layout, &grid, placed, pins)?;
        }

        let var = interp.var(data.var);
        let names = &interp.forest;

        sheets.push(Sheet {
            name: format!("{}/{}", names.name(var.ns), names.name(var.name)),
            grid,
            pins: since(shapes, pins.shapes.len()),
            bounds: since(bounds, pins.bounds.len()),
            slots: since(slots, pins.slots.len()),
            packs: since(packs, placed.packs.len()),
            tails: since(tails, placed.tails.len()),
            places: since(places, placed.places.len()),
            types: since(types, placed.types.len()),
            buses: (0, 0),
            written: (0, 0),
            degrees: (0, 0),
        });

        Ok(())
    }

    fn check(&mut self, table: usize) -> Result<()> {
        let cs = ConstraintSystem::<Block128>::new();

        let mut written = Vec::new();
        roots::write(self, table, &mut Build::new(&cs), &mut written)?;

        let degrees = degrees(&cs.build());

        for group in &written {
            let past = range(group.roots)
                .map(|root| degrees[root])
                .find(|&degree| degree > BUDGET);

            if let Some(degree) = past {
                let error = Error::from(Fault::Degree(degree));
                return Err(match group.span {
                    Some(span) => error.at(span),
                    None => error,
                });
            }
        }

        let sheet = &mut self.sheets[table];

        sheet.written = since(self.written.len(), self.written.len() + written.len());
        sheet.degrees = since(self.degrees.len(), self.degrees.len() + degrees.len());

        self.written.extend(written);
        self.degrees.extend(degrees);

        Ok(())
    }

    fn circuit<F: TowerField + HardwareField>(&self, table: usize) -> errors::Result<Circuit<F>> {
        let sheet = &self.sheets[table];

        let mut circuit = Circuit::new(&sheet.name, sheet.grid.height.height as usize)?;

        let mut cols: Vec<Col> = Vec::new();
        let mut groups: Vec<(u32, Packed)> = Vec::new();
        let mut physical = 0;

        for (expansion, _) in self.layout.entries(table) {
            match expansion {
                Expansion::PassThrough { count, storage } => {
                    let range = circuit.pass_through(count as usize, column_type(storage));

                    cols.extend(range.iter());

                    physical += count;
                }
                Expansion::ExpandBits { count, storage } => {
                    let packed = circuit.expand_bits(count as usize, column_type(storage));
                    for at in 0..count as usize {
                        cols.extend(packed.bits(at).iter());
                    }

                    groups.push((physical, packed));

                    physical += count;
                }
                Expansion::ReusePassThrough { start, count } => {
                    let source = groups
                        .iter()
                        .rev()
                        .find(|&&(first, _)| first <= start)
                        .map(|(first, packed)| {
                            PhysRange::from(packed).slice((start - first) as usize, count as usize)
                        })
                        .ok_or(errors::Error::InvariantViolation {
                            message: "whole view of columns no expanded group commits",
                        })?;

                    cols.extend(circuit.reuse_pass_through(source).iter());
                }
                Expansion::ControlBits { count } => {
                    let range = circuit.columns(count as usize, ColumnType::Bit);

                    cols.extend(range.iter());

                    physical += count;
                }
            }
        }

        for &pin in &self.pins.shapes[range(sheet.pins)] {
            circuit.fix(cols[pin.column as usize], self.shape(pin));
        }

        for bound in &self.pins.bounds[range(sheet.bounds)] {
            let value = F::from(bound.value);
            circuit.boundary(cols[bound.column as usize], bound.row as usize, value);
        }

        for &(column, row) in &self.pins.slots[range(sheet.slots)] {
            circuit.publish(cols[column as usize], row as usize);
        }

        for endpoint in &self.buses.endpoints[range(sheet.buses)] {
            circuit.bus(endpoint.bus, self.buses.spec(endpoint, &cols));
        }

        roots::write(self, table, &mut Build::new(circuit.cs()), &mut Vec::new()).map_err(
            |_| errors::Error::InvariantViolation {
                message: "roots that assembly wrote fail on build",
            },
        )?;

        Ok(circuit)
    }

    fn shape<F: TowerField>(&self, pin: Pin) -> FixedShape<F> {
        let Values { store, runs, rows } = &self.pins.values;

        let get = |at: u32| F::from(store.get(pin.ty, at));
        let many = |(start, count): (u32, u32)| (start..start + count).map(get).collect();

        match pin.shape {
            Settled::Constant(0) => FixedShape::Sparse(Vec::new()),
            Settled::Constant(value) => FixedShape::Periodic {
                period: 1,
                values: vec![F::from(value)],
            },
            Settled::Shaped(Shape::Cadence {
                stride,
                count,
                origin,
                values,
            }) => FixedShape::Cadence {
                stride: stride as usize,
                count: count as usize,
                origin: origin as usize,
                values: many(values),
            },
            Settled::Shaped(Shape::Segments { runs: at, values }) => FixedShape::Segments(
                runs[range(at)]
                    .iter()
                    .zip(values.0..)
                    .map(|(&(origin, count), value)| CadenceSegment {
                        stride: 1,
                        count: count as usize,
                        origin: origin as usize,
                        values: vec![get(value)],
                    })
                    .collect(),
            ),
            Settled::Shaped(Shape::Sparse { rows: at, values }) => FixedShape::Sparse(
                rows[range(at)]
                    .iter()
                    .zip(values.0..)
                    .map(|(&row, value)| (row as usize, get(value)))
                    .collect(),
            ),
            Settled::Shaped(Shape::Dense(values)) => FixedShape::Dense(many(values)),
        }
    }

    fn label(&self, kind: Kind, span: Option<Span>, table: usize) -> &'static str {
        let position = span.and_then(|span| self.positions.get(&span));
        let place = position.map_or(self.sheets[table].name.as_str(), String::as_str);

        intern(format!("{} {place}", kind.word()))
    }
}

#[derive(Debug)]
struct Sheet {
    name: String,
    grid: Grid,
    pins: (u32, u32),
    bounds: (u32, u32),
    slots: (u32, u32),
    packs: (u32, u32),
    tails: (u32, u32),
    places: (u32, u32),
    types: (u32, u32),
    buses: (u32, u32),
    written: (u32, u32),
    degrees: (u32, u32),
}

#[derive(Debug)]
struct Placed {
    values: Vec<Columns>,
    cells: Vec<Cells>,
    fixed: Vec<Columns>,
    apart: Vec<bool>,
    hot: Vec<(u32, u32)>,
    gates: Vec<u32>,
    packs: Vec<(u32, u32)>,
    tails: Vec<(u32, u32)>,
    zeros: Vec<(u32, u32)>,
    places: Vec<Place>,
    types: Vec<ColumnType>,
}

impl Placed {
    fn whole(&mut self, holder: Holder, column: u32) {
        match holder {
            Holder::Value { node, .. } => self.values[node as usize].word = Some(column),
            Holder::Cells { node, .. } => self.cells[node as usize].field = Some(column),
            Holder::Column { column: fixed } => {
                self.fixed[fixed as usize].word = Some(column);
                self.apart[fixed as usize] = true;
            }
            Holder::Packed { node } => {
                self.values[node as usize].word = Some(column);
                self.packs.push((node, column));
            }
            Holder::Gate { .. }
            | Holder::OneHot { .. }
            | Holder::Tail { .. }
            | Holder::Zero { .. } => {}
        }
    }

    fn bits(&mut self, holder: Holder, bits: (u32, u32)) {
        match holder {
            Holder::Value { node, .. } => self.values[node as usize].bits = bits,
            Holder::Cells { node, .. } => self.cells[node as usize].bits = bits,
            Holder::Column { column } => self.fixed[column as usize].bits = bits,
            Holder::OneHot { column, .. } => self.hot[column as usize] = bits,
            Holder::Tail { .. } => self.tails.push(bits),
            Holder::Zero { .. } => self.zeros.push(bits),
            Holder::Gate { .. } | Holder::Packed { .. } => {}
        }
    }

    fn view(&mut self, holder: Holder, column: u32) {
        match holder {
            Holder::Value { node, .. } => self.values[node as usize].word = Some(column),
            Holder::Column { column: fixed } => self.fixed[fixed as usize].word = Some(column),
            _ => {}
        }
    }

    fn control(&mut self, holder: Holder, column: u32) {
        match holder {
            Holder::Column { column: fixed } => {
                self.fixed[fixed as usize] = Columns {
                    word: Some(column),
                    bits: (column, 1),
                }
            }
            Holder::Gate { selector } => self.gates[selector as usize] = column,
            _ => {}
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Columns {
    pub(super) word: Option<u32>,
    pub(super) bits: (u32, u32),
}

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Cells {
    pub(super) field: Option<u32>,
    pub(super) bits: (u32, u32),
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Place {
    Whole(u32),
    Bit(u32, u8),
}

#[derive(Debug, Default)]
struct Pins {
    values: Values,
    shapes: Vec<Pin>,
    bounds: Vec<Bound>,
    slots: Vec<(u32, u32)>,
}

impl Pins {
    fn value(&self, pin: Pin, row: u32) -> u128 {
        let Values { store, runs, rows } = &self.values;
        match pin.shape {
            Settled::Constant(value) => value,
            Settled::Shaped(shape) => shape.at(pin.ty, (store, runs, rows), row),
        }
    }
}

#[derive(Debug, Default)]
struct Values {
    store: Store,
    runs: Vec<(u32, u32)>,
    rows: Vec<u32>,
}

/// Shape virtual column `column` is fixed to, its values
/// the tower coordinates of type `ty` that `Values` holds.
#[derive(Clone, Copy, Debug)]
struct Pin {
    column: u32,
    ty: Scalar,
    shape: Settled,
}

/// Constant virtual column `column` takes on row `row`, as tower coordinates.
#[derive(Clone, Copy, Debug)]
struct Bound {
    column: u32,
    row: u32,
    value: u128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// Constraints and checks of the entry of this op.
    Entry(&'static str),

    /// Committed value equal to what its node computes.
    Define,

    /// Committed value carried onto the next row.
    Copy,

    /// Committed value held at zero where it does not live.
    Pin,

    /// Whole column of narrow word equal to its bits.
    Packed,

    /// Spare bits held at zero.
    Tail,

    /// Stream equal to its element on that element's row.
    Tie,

    /// State on the next row equal to the value its path passes.
    Transition,

    /// State on its loop's opening row equal to its start.
    Seed,

    /// Asserted bit held at 1.
    Assert,

    /// Asserted words held equal.
    AssertEqual,

    /// Result of `:pair` call equal to its argument on its call row.
    Port,
}

impl Kind {
    fn word(self) -> &'static str {
        match self {
            Self::Entry(op) => op,
            Self::Define => "define",
            Self::Copy => "copy",
            Self::Pin => "pin",
            Self::Packed => "packed",
            Self::Tail => "tail",
            Self::Tie => "tie",
            Self::Transition => "transition",
            Self::Seed => "seed",
            Self::Assert => "assert",
            Self::AssertEqual => "assert=",
            Self::Port => "port",
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Written {
    kind: Kind,
    span: Option<Span>,
    label: &'static str,
    gate: Gate,
    roots: (u32, u32),
}

/// Assembles every table of `layout`, refusing at its span each
/// `publish` in table function, each root past the degree budget
/// and each entry that refuses the faces layout planned for it.
pub(crate) fn assemble(
    layout: Layout,
    params: Vec<(Value, Seed)>,
    interp: &Interpreter,
    sources: &SourceMap,
) -> Result<Assembly> {
    let staged = layout.schedule().staged();

    let (nodes, columns) = (staged.nodes().len(), staged.columns().len());
    let tables = staged.tables().len();
    let selectors = layout.selection().selectors.len();
    let positions = positions(staged, sources);

    let mut assembly = Assembly {
        layout,
        params,
        sheets: Vec::with_capacity(tables),
        placed: Placed {
            values: vec![Columns::default(); nodes],
            cells: vec![Cells::default(); nodes],
            fixed: vec![Columns::default(); columns],
            apart: vec![false; columns],
            hot: vec![(0, 0); columns],
            gates: vec![0; selectors],
            packs: Vec::new(),
            tails: Vec::new(),
            zeros: Vec::new(),
            places: Vec::new(),
            types: Vec::new(),
        },
        pins: Pins::default(),
        buses: Buses::default(),
        positions,
        written: Vec::new(),
        degrees: Vec::new(),
    };

    for table in 0..tables {
        assembly.sheet(interp, table)?;
    }

    for table in 0..tables {
        let Assembly {
            layout,
            sheets,
            placed,
            buses,
            ..
        } = &mut assembly;

        sheets[table].buses = buses.record(layout, sheets, placed, table)?;
    }

    for table in 0..tables {
        assembly.check(table)?;
    }

    Ok(assembly)
}

fn replay(layout: &Layout, table: usize, placed: &mut Placed) -> Result<()> {
    let staged = layout.schedule().staged();

    let mut starts: Vec<(u32, Holder)> = Vec::new();
    let (mut virtuals, mut physical) = (0, 0);

    for (expansion, holders) in layout.entries(table) {
        match expansion {
            Expansion::PassThrough { count, storage } => {
                for (offset, &holder) in holders.iter().enumerate() {
                    placed.whole(holder, virtuals + offset as u32);
                }

                placed
                    .places
                    .extend((physical..physical + count).map(Place::Whole));
                placed
                    .types
                    .extend(iter::repeat_n(column_type(storage), count as usize));

                virtuals += count;
                physical += count;
            }
            Expansion::ExpandBits { count, storage } => {
                let width = storage.bits();

                let mut bit = 0;
                for (at, &holder) in holders.iter().enumerate() {
                    let taken = taken(staged, holder);

                    if bit % width == 0 && fills(staged, &holders[at..], width) {
                        starts.push((physical + bit / width, holder));
                    }

                    placed.bits(holder, (virtuals + bit, taken));

                    bit += taken;
                }

                for column in physical..physical + count {
                    let bits = (0..width).map(|bit| Place::Bit(column, bit as u8));

                    placed.places.extend(bits);
                }

                placed
                    .types
                    .extend(iter::repeat_n(column_type(storage), count as usize));

                virtuals += count * width;
                physical += count;
            }
            Expansion::ReusePassThrough { start, count } => {
                for offset in 0..count {
                    let &(_, holder) = starts
                        .iter()
                        .find(|&&(at, _)| at == start + offset)
                        .ok_or(Error::from(Fault::Reused))?;

                    placed.view(holder, virtuals + offset);
                }

                placed
                    .places
                    .extend((start..start + count).map(Place::Whole));

                virtuals += count;
            }
            Expansion::ControlBits { count } => {
                for (offset, &holder) in holders.iter().enumerate() {
                    placed.control(holder, virtuals + offset as u32);
                }

                placed
                    .places
                    .extend((physical..physical + count).map(Place::Whole));
                placed
                    .types
                    .extend(iter::repeat_n(ColumnType::Bit, count as usize));

                virtuals += count;
                physical += count;
            }
        }
    }

    Ok(())
}

fn fix(
    layout: &Layout,
    table: usize,
    grid: &Grid,
    placed: &mut Placed,
    pins: &mut Pins,
    first_zero: usize,
) -> Result<()> {
    let staged = layout.schedule().staged();
    let selection = layout.selection();
    let loops = range(staged.tables()[table].loops);

    for selector in range(selection.tables[table]) {
        let spans = &selection.spans[range(selection.covers[selector])];
        let shape = grid.selector(spans, selection.ordered[selector], &mut pins.values)?;

        pins.shapes.push(Pin {
            column: placed.gates[selector],
            ty: Scalar::Word(1),
            shape,
        });
    }

    for (at, column) in staged.columns().iter().enumerate() {
        if !loops.contains(&(column.owner as usize)) {
            continue;
        }

        let (key, ty) = ((at as u32, column.owner), column.ty);
        let fixed = placed.fixed[at];

        if let Some(word) = fixed.word {
            let shape = grid.fixed(staged, key, ty, |raw| tower(ty, raw), &mut pins.values)?;
            pins.shapes.push(Pin {
                column: word,
                ty,
                shape,
            });
        }

        if fixed.word.is_none() || placed.apart[at] {
            let (first, count) = fixed.bits;
            for k in 0..count {
                let bit = |raw| (tower(ty, raw) >> k) & 1;

                let shape = grid.fixed(staged, key, Scalar::Word(1), bit, &mut pins.values)?;
                pins.shapes.push(Pin {
                    column: first + k,
                    ty: Scalar::Word(1),
                    shape,
                });
            }
        }

        let hot = placed.hot[at];

        if hot.1 == 0 {
            continue;
        }

        for (k, &value) in layout.one_hot(at as u32).iter().enumerate() {
            let marks = |raw| u128::from(raw == value);

            let shape = grid.fixed(staged, key, Scalar::Word(1), marks, &mut pins.values)?;
            pins.shapes.push(Pin {
                column: hot.0 + k as u32,
                ty: Scalar::Word(1),
                shape,
            });
        }
    }

    for &(first, count) in &placed.zeros[first_zero..] {
        pins.shapes.extend((first..first + count).map(|column| Pin {
            column,
            ty: Scalar::Word(1),
            shape: Settled::Constant(0),
        }));
    }

    Ok(())
}

fn bound(layout: &Layout, table: usize, grid: &Grid, placed: &Placed, pins: &mut Pins) {
    let staged = layout.schedule().staged();
    let bounds = &layout.selection().bounds;

    for at in range(staged.tables()[table].loops) {
        let looped = &staged.loops()[at];

        let Some(&row) = grid.starts(at as u32).first() else {
            continue;
        };

        for index in range(looped.states) {
            let state = staged.states()[index];

            let (true, Arg::Const(start)) = (bounds[index], state.start) else {
                continue;
            };

            let value = staged.consts()[start as usize].coordinates();
            let columns = placed.values[state.node as usize];

            match columns.word {
                Some(column) => pins.bounds.push(Bound { column, row, value }),
                None => {
                    let (first, count) = columns.bits;
                    pins.bounds.extend((0..count).map(|k| Bound {
                        column: first + k,
                        row,
                        value: (value >> k) & 1,
                    }));
                }
            }
        }
    }
}

/// Gives every `^:public` leaf of the main table, in parameter
/// order, then every leaf it publishes, in the order the evaluator
/// publishes, one public slot on the row holding it.
fn publish_slots(layout: &Layout, grid: &Grid, placed: &Placed, pins: &mut Pins) -> Result<()> {
    let schedule = layout.schedule();
    let staged = schedule.staged();
    let table = &staged.tables()[0];

    for at in range(table.nodes) {
        let node = &staged.nodes()[at];

        if node.op != Op::Input || node.seed.kind != SeedKind::Public {
            continue;
        }

        let slot = match whole(placed.values[at]) {
            Some(column) => Some((column, schedule.row(at as u32))),
            None => streamed(layout, grid, placed, at as u32),
        };

        let unplaced = || Error::from(Fault::Unplaced("^:public")).at(node.span);

        pins.slots.push(slot.ok_or_else(unplaced)?);
    }

    let mut refused = None;

    grid.publishes(staged, &mut |effect, iteration| {
        let effect = &staged.effects()[effect as usize];
        let base = effect
            .owner
            .map_or(0, |owner| grid.starts(owner)[iteration as usize]);

        for &arg in &staged.args()[range(effect.args)] {
            let Arg::Term(term) = arg else {
                refused = refused.or(Some((Fault::Unplaced("publish"), effect.span)));
                continue;
            };

            let leaf = term.index() as u32;
            let ready = schedule.ready_in(leaf, effect.owner);

            match (column(layout, placed, leaf), ready) {
                (Some(column), Some(ready)) => pins.slots.push((column, base + ready)),
                (None, _) => refused = refused.or(Some((Fault::Unplaced("publish"), effect.span))),
                (_, None) => refused = refused.or(Some((Fault::Unready("publish"), effect.span))),
            }
        }
    });

    match refused {
        Some((fault, span)) => Err(Error::from(fault).at(span)),
        None => Ok(()),
    }
}

fn streamed(layout: &Layout, grid: &Grid, placed: &Placed, input: u32) -> Option<(u32, u32)> {
    let schedule = layout.schedule();
    let staged = schedule.staged();

    range(staged.tables()[0].nodes).find_map(|at| {
        let node = &staged.nodes()[at];
        let elements = &staged.args()[range(node.args)];

        let k = elements
            .iter()
            .position(|&arg| arg == Arg::Term(TermId::new(input)))?;

        let looped = schedule
            .scope(at as u32)
            .filter(|_| node.op == Op::Stream)?;
        let origin = *grid.starts(looped).get(k)?;

        Some((whole(placed.values[at])?, origin + schedule.row(at as u32)))
    })
}

fn column(layout: &Layout, placed: &Placed, node: u32) -> Option<u32> {
    if let Some(column) = whole(placed.values[node as usize]) {
        return Some(column);
    }

    let staged = layout.schedule().staged();
    let data = &staged.nodes()[node as usize];

    match (data.op, &staged.args()[range(data.args)]) {
        (Op::Prim("bit"), &[Arg::Term(value), Arg::Const(at)]) => {
            let Constant::Int(place) = staged.consts()[at as usize] else {
                return None;
            };

            let (first, count) = placed.values[value.index()].bits;
            let place = u32::try_from(place.unsigned()?).ok()?;

            (place < count).then_some(first + place)
        }
        _ => None,
    }
}

fn whole(columns: Columns) -> Option<u32> {
    columns
        .word
        .or((columns.bits.1 == 1).then_some(columns.bits.0))
}

fn positions(staged: &Staged, sources: &SourceMap) -> HashMap<Span, String> {
    let spans = staged
        .nodes()
        .iter()
        .map(|node| node.span)
        .chain(staged.loops().iter().map(|looped| looped.span))
        .chain(staged.effects().iter().map(|effect| effect.span));

    let mut positions = HashMap::new();
    for span in spans {
        positions.entry(span).or_insert_with(|| {
            let location = sources.location(span.file, span.start);

            format!(
                "{}:{}:{}",
                sources.name(span.file),
                location.line,
                location.column
            )
        });
    }

    positions
}

fn degrees<F: TowerField>(ast: &ConstraintAst<F>) -> Vec<u32> {
    let mut nodes: Vec<u32> = Vec::with_capacity(ast.arena.len());
    for at in 0..ast.arena.len() {
        let degree = match ast.arena.get(ExprId(at as u32)) {
            ConstraintExpr::Cell(_) => 1,
            ConstraintExpr::Const(_) => 0,
            ConstraintExpr::Add(x, y) => nodes[x.0 as usize].max(nodes[y.0 as usize]),
            ConstraintExpr::Mul(x, y) => nodes[x.0 as usize] + nodes[y.0 as usize],
            ConstraintExpr::Scale(_, x) => nodes[x.0 as usize],
            ConstraintExpr::Sum(terms) => terms
                .iter()
                .map(|term| nodes[term.0 as usize])
                .max()
                .unwrap_or(0),
        };

        nodes.push(degree);
    }

    ast.roots
        .iter()
        .map(|root| nodes[root.0 as usize])
        .collect()
}

/// Interns `text` for the life of the process,
/// leaking each distinct text once.
fn intern(text: String) -> &'static str {
    static LABELS: OnceLock<Mutex<HashSet<&'static str>>> = OnceLock::new();

    let mut labels = LABELS
        .get_or_init(Mutex::default)
        .lock()
        .unwrap_or_else(PoisonError::into_inner);

    if let Some(&label) = labels.get(text.as_str()) {
        return label;
    }

    let label: &'static str = Box::leak(text.into_boxed_str());

    labels.insert(label);

    label
}

/// Converts fixed value `raw` of type `ty`, which the staged
/// store keeps flat for field elements, to tower coordinates.
fn tower(ty: Scalar, raw: u128) -> u128 {
    match ty {
        Scalar::Field(tower) => Field::from_flat(tower, raw).coordinates(),
        _ => raw,
    }
}

fn taken(staged: &Staged, holder: Holder) -> u32 {
    match holder {
        Holder::Value { node, .. } => width(staged.nodes()[node as usize].ty),
        Holder::Column { column } => width(staged.columns()[column as usize].ty),
        Holder::Cells { count, .. }
        | Holder::OneHot { count, .. }
        | Holder::Tail { count }
        | Holder::Zero { count } => count,
        Holder::Gate { .. } | Holder::Packed { .. } => 0,
    }
}

fn width(ty: Scalar) -> u32 {
    match ty {
        Scalar::Word(width) => u32::from(width),
        Scalar::Field(tower) => tower.bits(),
        Scalar::Int(_) => 0,
    }
}

fn fills(staged: &Staged, holders: &[Holder], width: u32) -> bool {
    let Some((&first, rest)) = holders.split_first() else {
        return false;
    };

    let mut bit = taken(staged, first);
    let alone = matches!(first, Holder::Value { .. } | Holder::Column { .. }) && bit <= width;

    for &holder in rest {
        if bit >= width {
            break;
        }

        if !matches!(holder, Holder::Tail { .. } | Holder::Zero { .. }) {
            return false;
        }

        bit += taken(staged, holder);
    }

    alone && bit >= width
}

fn column_type(storage: Storage) -> ColumnType {
    match storage {
        Storage::B8 => ColumnType::B8,
        Storage::B16 => ColumnType::B16,
        Storage::B32 => ColumnType::B32,
        Storage::B64 => ColumnType::B64,
        Storage::B128 => ColumnType::B128,
    }
}

fn since(start: usize, end: usize) -> (u32, u32) {
    (start as u32, (end - start) as u32)
}
