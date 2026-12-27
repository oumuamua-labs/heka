// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod bus;
mod certificate;
mod plan;
mod report;
mod roots;
mod rust;
mod text;

pub mod vectors;

pub(super) mod fault;
pub(super) mod rows;

pub use certificate::Certificate;
pub use report::Report;
pub use rust::{Misfit, Rust};
pub use text::Text;

use std::collections::{HashMap, HashSet};
use std::sync::{Mutex, OnceLock, PoisonError};
use std::{iter, slice};

use heka_rt::ast;
use heka_rt::field::{self, Limbs, Tower};
use heka_rt::plan::{Cells, Columns, Place};
use heka_rt::shape::{Settled, Shape, Store, range};
use hekate_core::errors;
use hekate_core::trace::{ColumnType, TraceCompatibleField};
use hekate_math::{Block256, HardwareField, PackableField, TowerField};
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::{Circuit, CircuitProgram, Col, Packed, PhysRange};
use hekate_program::constraint::builder::ConstraintSystem;
use hekate_program::constraint::{ConstraintAst, ConstraintExpr, ExprId};
use hekate_program::permutation::{Source, validate_fixed_selectors};
use hekate_program::{
    Air, CadenceSegment, FixedColumn, FixedShape, ProgramInstance, ProgramWitness,
    validate_fixed_columns,
};

use super::Interpreter;
use super::check::{EffectKind, Signature};
use super::fault::{Error, Fault, Result, diagnostic};
use super::layout::fault::LayoutFault;
use super::layout::{BUDGET, Expansion, Gate, Holder, Layout, Lives, Start, Storage};
use super::native;
use super::prim::Build;
use super::stage::{Constant, Staged};
use super::term::{Arg, Op, Scalar, Seed, SeedKind, TermId};
use super::value::{Field, Value};
use crate::diag::Diagnostic;
use crate::source::{SourceMap, Span};

use bus::Buses;
use fault::AssemblyFault;
use rows::Grid;

/// Constraint system and witness plan of every table of one layout.
/// Columns, fixed shapes, boundaries and public slots are data, and
/// each build writes the roots again through prim's `Trace` backend.
#[derive(Debug)]
pub struct Assembly {
    layout: Layout,
    signature: Signature,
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

    /// Shows where each table sits in the program and
    /// which demand of the staged graph each group of
    /// roots serves, as `hkc build` writes it.
    pub fn certificate(&self) -> Certificate<'_> {
        Certificate { assembly: self }
    }

    /// Shows every table's rows, bytes per row, expander entries,
    /// roots, pins and public slots, as `hkc report` prints them.
    pub fn report<'a>(&'a self, interp: &'a Interpreter) -> Report<'a> {
        Report {
            assembly: self,
            interp,
        }
    }

    /// Gathers the Rust of this assembly's instance,
    /// which `hkc build` writes under its header.
    ///
    /// # Errors
    /// Parameter whose name or type has no Rust form, at its span.
    pub fn rust<'a>(
        &'a self,
        interp: &'a Interpreter,
    ) -> core::result::Result<Rust<'a>, Diagnostic> {
        Rust::new(self, interp).map_err(|error| diagnostic(interp, error))
    }

    /// Builds the main table's circuit program, each called
    /// table attached as chiplet with its own trace.
    ///
    /// # Errors
    /// hekate's refusal of one recorded table, at that table's definition.
    pub fn build<F>(
        &self,
        interp: &Interpreter,
    ) -> core::result::Result<CircuitProgram<F>, Diagnostic>
    where
        F: TowerField
            + HardwareField
            + TraceCompatibleField
            + PackableField
            + From<Block256>
            + 'static,
        <F as PackableField>::Packed: Copy + Send + Sync,
    {
        let refused = |table, error| diagnostic(interp, self.refused(table, None, error));

        let mut main = self
            .hosting::<F>(0)
            .map_err(|(table, error)| refused(table, error))?;

        for table in self.attached() {
            let height = self.sheets[table].grid.height;
            match self.layout.schedule().staged().tables()[table].native {
                Some(at) => {
                    let linked = &native::LINKED[at as usize];
                    let defs =
                        native::defs::<F>(at, height.height as usize, height.blocks as usize)
                            .map_err(|error| refused(table, error))?;

                    if defs.len() != linked.hooks.tables {
                        let error = errors::Error::Protocol {
                            protocol: linked.path,
                            message: "tables other in count than the native declares",
                        };

                        return Err(refused(table, error));
                    }

                    for def in defs {
                        main.attach(def);
                    }
                }
                None => {
                    let chiplet = self
                        .hosting::<F>(table)
                        .and_then(|circuit| {
                            circuit
                                .compile()
                                .and_then(|program| ChipletDef::from_air(&program))
                                .map_err(|error| (table, error))
                        })
                        .map_err(|(table, error)| refused(table, error))?;

                    main.attach(chiplet);
                }
            }
        }

        main.compile().map_err(|error| refused(0, error))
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
        plan::witness(self, interp, inputs).map_err(|error| diagnostic(interp, error))
    }

    /// Gives the circuit's non-static `inputs` as the types
    /// of their parameters, coerced as `witness` coerces them.
    ///
    /// # Errors
    /// Inputs other than the circuit's in count, or one its type refuses.
    pub fn coerce(
        &self,
        interp: &mut Interpreter,
        inputs: &[Value],
    ) -> core::result::Result<Vec<Value>, Diagnostic> {
        plan::coerced(self, interp, inputs).map_err(|error| diagnostic(interp, error))
    }

    /// Returns the Rust path of each native the program
    /// calls, one per native table in table order.
    pub fn natives(&self) -> impl Iterator<Item = &'static str> + '_ {
        self.layout
            .schedule()
            .staged()
            .tables()
            .iter()
            .filter_map(|table| table.native)
            .map(|at| native::LINKED[at as usize].path)
    }

    /// Returns the index of each chiplet a native attaches,
    /// counted over the chiplets `build` attaches, in its order.
    pub fn native_chiplets(&self) -> Vec<usize> {
        let staged = self.layout.schedule().staged();

        let mut chiplets = Vec::new();
        let mut next = 0;

        for (table, count) in self.chiplets() {
            if staged.tables()[table].native.is_some() {
                chiplets.extend(next..next + count);
            }

            next += count;
        }

        chiplets
    }

    /// Counts the hint terms of every table, one per
    /// leaf of a hint form whatever rows it fills.
    pub fn unsafe_hints(&self) -> usize {
        self.staged()
            .nodes()
            .iter()
            .filter(|node| node.op == Op::Hint)
            .count()
    }

    pub fn staged(&self) -> &Staged {
        self.layout.schedule().staged()
    }

    /// The values in `inputs` that public parameters take,
    /// `None` where `inputs` holds other than one per parameter.
    pub fn public_inputs<'v>(
        &self,
        inputs: &'v [Value],
    ) -> Option<impl Iterator<Item = &'v Value>> {
        let params = self.params();

        if inputs.len() != params.len() {
            return None;
        }

        let publics = params
            .iter()
            .zip(inputs)
            .filter(|((_, seed), _)| seed.kind == SeedKind::Public)
            .map(|(_, input)| input);

        Some(publics)
    }

    pub(super) fn params(&self) -> &[(Value, Seed)] {
        &self.signature.params
    }

    /// Gives the tables `build` attaches as chiplets, in its order.
    fn attached(&self) -> impl Iterator<Item = usize> + '_ {
        let schedule = self.layout.schedule();

        (1..self.sheets.len()).filter(move |&table| {
            self.sheets[table].grid.height.height > 0 && schedule.host(table).is_none()
        })
    }

    /// Gives each table `build` attaches with the
    /// count of chiplets it attaches, in its order.
    fn chiplets(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        let staged = self.layout.schedule().staged();

        self.attached().map(move |table| {
            let count = staged.tables()[table]
                .native
                .map_or(1, |at| native::LINKED[at as usize].hooks.tables);

            (table, count)
        })
    }

    fn mounted(&self, table: usize) -> impl Iterator<Item = usize> + '_ {
        let schedule = self.layout.schedule();

        (1..self.sheets.len()).filter(move |&mounted| {
            schedule.host(mounted) == Some(table as u32)
                && self.sheets[mounted].grid.height.height > 0
        })
    }

    /// Builds the circuit of `table` with each table it hosts
    /// mounted in table order, each refusal beside its own table.
    fn hosting<F>(&self, table: usize) -> core::result::Result<Circuit<F>, (usize, errors::Error)>
    where
        F: TowerField
            + HardwareField
            + TraceCompatibleField
            + PackableField
            + From<Block256>
            + 'static,
        <F as PackableField>::Packed: Copy + Send + Sync,
    {
        let mut circuit = self.circuit::<F>(table).map_err(|error| (table, error))?;
        for mounted in self.mounted(table) {
            let chiplet = self
                .hosting::<F>(mounted)?
                .compile()
                .and_then(|program| ChipletDef::from_air(&program))
                .map_err(|error| (mounted, error))?;

            circuit.mount(chiplet);
        }

        Ok(circuit)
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

        let defined = interp
            .defined
            .iter()
            .find(|&&(known, _)| known == data.var)
            .map(|&(_, span)| span);

        sheets.push(Sheet {
            name: format!("{}/{}", names.name(var.ns), names.name(var.name)),
            defined,
            grid,
            pins: since(shapes, pins.shapes.len()),
            bounds: since(bounds, pins.bounds.len()),
            slots: since(slots, pins.slots.len()),
            packs: since(packs, placed.packs.len()),
            tails: since(tails, placed.tails.len()),
            zeros: since(zeros, placed.zeros.len()),
            places: since(places, placed.places.len()),
            types: since(types, placed.types.len()),
            buses: (0, 0),
            written: (0, 0),
            degrees: (0, 0),
        });

        Ok(())
    }

    fn check(&mut self, table: usize) -> Result<()> {
        let cs = ConstraintSystem::<Block256>::new();

        let mut written = Vec::new();
        roots::write(self, table, &mut Build::new(&cs), &mut written)?;

        let degrees = degrees(&cs.build());

        for group in &written {
            let past = range(group.roots)
                .map(|root| degrees[root])
                .find(|&degree| degree > BUDGET);

            if let Some(degree) = past {
                let error = Error::from(AssemblyFault::Degree(degree));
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

    fn columns<F: TowerField + HardwareField>(
        &self,
        table: usize,
    ) -> errors::Result<(Circuit<F>, Vec<Col>)> {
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

        Ok((circuit, cols))
    }

    fn circuit<F: TowerField + HardwareField + From<Block256>>(
        &self,
        table: usize,
    ) -> errors::Result<Circuit<F>> {
        let sheet = &self.sheets[table];

        let (mut circuit, cols) = self.columns::<F>(table)?;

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
            circuit.bus(endpoint.bus.name(), self.buses.spec(endpoint, &cols)?);
        }

        let constraints =
            plan::constraints(self, table).map_err(|_| errors::Error::InvariantViolation {
                message: "roots that assembly wrote fail on build",
            })?;

        ast::replay(circuit.cs(), &constraints)?;

        Ok(circuit)
    }

    /// Runs hekate's validators on each fixed column, boundary, public
    /// slot and bus endpoint of `table` alone, refusing at the span of
    /// the one refused, or at the table's definition when it has none.
    fn validate(&self, table: usize) -> Result<()> {
        let sheet = &self.sheets[table];

        let refused = |span, error| self.refused(table, span, error);

        let (circuit, cols) = self
            .columns::<Block256>(table)
            .map_err(|error| refused(None, error))?;

        let program = circuit.compile().map_err(|error| refused(None, error))?;
        let layout = program.virtual_column_layout();

        let width = cols.len();
        let rows = sheet.grid.height.height as usize;
        let vars = Some(rows.trailing_zeros() as usize);

        let pins = &self.pins.shapes[range(sheet.pins)];
        let fixed: Vec<FixedColumn<Block256>> = pins
            .iter()
            .map(|&pin| FixedColumn {
                col_idx: cols[pin.column as usize].index(),
                shape: self.shape(pin),
            })
            .collect();

        for (at, pin) in pins.iter().enumerate() {
            let current = &fixed[at];

            validate_fixed_columns(slice::from_ref(current), layout, vars)
                .map_err(|error| refused(pin.span, error))?;

            if let Some(prior) = fixed[..at]
                .iter()
                .find(|prior| prior.col_idx == current.col_idx)
            {
                validate_fixed_columns(&[prior.clone(), current.clone()], layout, vars)
                    .map_err(|error| refused(pin.span, error))?;
            }
        }

        let outside = errors::Error::Protocol {
            protocol: "circuit",
            message: "boundary constraint outside the trace",
        };

        for bound in &self.pins.bounds[range(sheet.bounds)] {
            if bound.column as usize >= width || bound.row as usize >= rows {
                return Err(refused(Some(bound.span), outside));
            }
        }

        let slots = &self.pins.slots[range(sheet.slots)];
        for (&(column, row), &span) in slots.iter().zip(&self.pins.sites[range(sheet.slots)]) {
            if column as usize >= width || row as usize >= rows {
                return Err(refused(Some(span), outside));
            }
        }

        let unread = errors::Error::Protocol {
            protocol: "circuit",
            message: "bus source column out of range",
        };

        for endpoint in &self.buses.endpoints[range(sheet.buses)] {
            let spec = self
                .buses
                .spec(endpoint, &cols)
                .map_err(|error| refused(endpoint.span, error))?;

            spec.validate_clock_stitching(endpoint.bus.name())
                .map_err(|error| refused(endpoint.span, error))?;

            for (source, _) in &spec.sources {
                if matches!(*source, Source::Column(column) if column >= width) {
                    return Err(refused(endpoint.span, unread));
                }
            }

            validate_fixed_selectors(&[(String::from(endpoint.bus.name()), spec)], &fixed)
                .map_err(|error| refused(endpoint.span, error))?;
        }

        Ok(())
    }

    fn refused(&self, table: usize, span: Option<Span>, error: errors::Error) -> Error {
        let error = Error::from(AssemblyFault::Circuit(error));
        match span.or(self.sheets[table].defined) {
            Some(span) => error.at(span),
            None => error,
        }
    }

    fn shape<F: TowerField + From<Block256>>(&self, pin: Pin) -> FixedShape<F> {
        let Values { store, runs, rows } = &self.pins.values;

        let get = |at: u32| F::from(Block256(store.get(pin.ty.pack(), at)));
        let many = |(start, count): (u32, u32)| (start..start + count).map(get).collect();

        match pin.shape {
            Settled::Constant([0, 0]) => FixedShape::Sparse(Vec::new()),
            Settled::Constant(value) => FixedShape::Periodic {
                period: 1,
                values: vec![F::from(Block256(value))],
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
    defined: Option<Span>,
    grid: Grid,
    pins: (u32, u32),
    bounds: (u32, u32),
    slots: (u32, u32),
    packs: (u32, u32),
    tails: (u32, u32),
    zeros: (u32, u32),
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
    clocks: Vec<(u32, u32)>,
    gates: Vec<u32>,
    links: Vec<u32>,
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
            Holder::Link { column: link } => self.links[link as usize] = column,
            Holder::Gate { .. }
            | Holder::OneHot { .. }
            | Holder::Clock { .. }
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
            Holder::Clock { owner, .. } => self.clocks[owner as usize] = bits,
            Holder::Tail { .. } => self.tails.push(bits),
            Holder::Zero { .. } => self.zeros.push(bits),
            Holder::Gate { .. } | Holder::Packed { .. } | Holder::Link { .. } => {}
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
                    word: None,
                    bits: (column, 1),
                }
            }
            Holder::Gate { selector } => self.gates[selector as usize] = column,
            _ => {}
        }
    }
}

#[derive(Debug, Default)]
struct Pins {
    values: Values,
    shapes: Vec<Pin>,
    bounds: Vec<Bound>,
    slots: Vec<(u32, u32)>,
    sites: Vec<Span>,
    publishes: Vec<u32>,
}

#[derive(Debug, Default)]
struct Values {
    store: Store<'static>,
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
    span: Option<Span>,
}

/// Constant virtual column `column` takes on row `row`, as tower coordinates.
#[derive(Clone, Copy, Debug)]
struct Bound {
    column: u32,
    row: u32,
    value: u128,
    span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// Constraints and checks of the entry of this op.
    Entry(&'static str),

    /// Committed value equal to what its node computes.
    Define,

    /// Committed value carried onto the next row.
    Copy,

    /// Committed value held at zero off the rows it lives on.
    Pin(Lives),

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
    fn keyword(self) -> &'static str {
        match self {
            Self::Entry(_) => "entry",
            other => other.word(),
        }
    }

    fn word(self) -> &'static str {
        match self {
            Self::Entry(op) => op,
            Self::Define => "define",
            Self::Copy => "copy",
            Self::Pin(_) => "pin",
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
    demand: Demand,
    span: Option<Span>,
    label: &'static str,
    gate: Gate,
    roots: (u32, u32),
}

/// Demand of the staged graph that one group of roots serves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Demand {
    Node(u32),

    /// State node `state` stepping along path `path`,
    /// counted among its loop's paths.
    Step {
        state: u32,
        path: u32,
    },

    /// State node on its loop's opening row.
    Start(u32),

    /// Assertion, counted among all effects.
    Effect(u32),

    /// Result `at` of `:pair` call `call`.
    Port {
        call: u32,
        at: u32,
    },

    Element {
        stream: u32,
        element: u32,
    },

    /// Tail, counted among its table's tails.
    Tail(u32),
}

/// Assembles every table of `layout`, refusing at its span each
/// `publish` in table function, each root past the degree budget
/// and each entry that refuses the faces layout planned for it.
pub(crate) fn assemble(
    layout: Layout,
    signature: Signature,
    interp: &Interpreter,
    sources: &SourceMap,
) -> Result<Assembly> {
    let staged = layout.schedule().staged();

    let (nodes, columns) = (staged.nodes().len(), staged.columns().len());
    let (tables, loops) = (staged.tables().len(), staged.loops().len());
    let selectors = layout.selection().selectors.len();
    let links = layout.selection().links.len();
    let positions = positions(staged, sources);

    let mut assembly = Assembly {
        layout,
        signature,
        sheets: Vec::with_capacity(tables),
        placed: Placed {
            values: vec![Columns::default(); nodes],
            cells: vec![Cells::default(); nodes],
            fixed: vec![Columns::default(); columns],
            apart: vec![false; columns],
            hot: vec![(0, 0); columns],
            clocks: vec![(0, 0); loops],
            gates: vec![0; selectors],
            links: vec![0; links],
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

        let native = assembly.layout.schedule().staged().tables()[table].native;

        if assembly.sheets[table].grid.height.height > 0 && native.is_none() {
            assembly.validate(table)?;
        }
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
                let mut offset = 0;
                for &holder in holders {
                    let columns = holder.columns(staged);

                    placed.whole(holder, virtuals + offset);
                    placed.places.extend((0..columns).map(|k| {
                        let column = physical + offset + k;
                        match flat(staged, holder) {
                            true => Place::Flat(column),
                            false => Place::Whole(column),
                        }
                    }));

                    offset += columns;
                }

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
                        .ok_or(Error::from(AssemblyFault::Reused))?;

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

    let loops = range(staged.tables()[table].loops);
    for (at, column) in staged.columns().iter().enumerate() {
        if loops.contains(&(column.owner as usize)) && layout.rides(at as u32) {
            placed.hot[at] = placed.clocks[column.owner as usize];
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
        let (run, counted) = (selection.blocks[selector], selection.ordered[selector]);

        pins.shapes.push(Pin {
            column: placed.gates[selector],
            ty: Scalar::Word(1),
            shape: grid.selector(spans, run, counted, &mut pins.values)?,
            span: None,
        });
    }

    for (link, &column) in selection.links.iter().zip(&placed.links) {
        if link.table as usize == table {
            pins.shapes.push(Pin {
                column,
                ty: Scalar::Word(32),
                shape: grid.link(&link.rows, &mut pins.values)?,
                span: None,
            });
        }
    }

    for (at, column) in staged.columns().iter().enumerate() {
        if !loops.contains(&(column.owner as usize)) {
            continue;
        }

        let (owner, ty) = (column.owner, column.ty);

        let raw = |iteration| staged.value(at as u32, iteration);

        let fixed = placed.fixed[at];
        let span = Some(staged.loops()[column.owner as usize].span);

        if let Some(word) = fixed.word {
            let half = whole_type(ty);
            for limb in 0..ty.limbs() {
                let value = |iteration| [tower(ty, raw(iteration))[limb as usize], 0];

                let shape = grid.fixed(owner, half, value, &mut pins.values)?;
                pins.shapes.push(Pin {
                    column: word + limb,
                    ty: half,
                    shape,
                    span,
                });
            }
        }

        if fixed.word.is_none() || placed.apart[at] {
            let (first, count) = fixed.bits;
            for k in 0..count {
                let bit = |iteration| [field::bits(tower(ty, raw(iteration)), k, 1), 0];

                let shape = grid.fixed(owner, Scalar::Word(1), bit, &mut pins.values)?;
                pins.shapes.push(Pin {
                    column: first + k,
                    ty: Scalar::Word(1),
                    shape,
                    span,
                });
            }
        }

        let hot = placed.hot[at];

        if hot.1 == 0 || layout.rides(at as u32) {
            continue;
        }

        for (k, &value) in layout.one_hot(at as u32).iter().enumerate() {
            let marks = |iteration| [u128::from(raw(iteration) == value), 0];

            let shape = grid.fixed(owner, Scalar::Word(1), marks, &mut pins.values)?;
            pins.shapes.push(Pin {
                column: hot.0 + k as u32,
                ty: Scalar::Word(1),
                shape,
                span,
            });
        }
    }

    let (offsets, spans) = layout.clocks();
    for owner in loops {
        let looped = &staged.loops()[owner];
        let (first, period) = (placed.clocks[owner].0, looped.trip + 1);

        for (k, &offset) in offsets[range(spans[owner])].iter().enumerate() {
            let marks = |iteration: u32| [u128::from(iteration % period == offset), 0];

            let shape = grid.fixed(owner as u32, Scalar::Word(1), marks, &mut pins.values)?;
            pins.shapes.push(Pin {
                column: first + k as u32,
                ty: Scalar::Word(1),
                shape,
                span: Some(looped.span),
            });
        }
    }

    for &(first, count) in &placed.zeros[first_zero..] {
        pins.shapes.extend((first..first + count).map(|column| Pin {
            column,
            ty: Scalar::Word(1),
            shape: Settled::Constant([0, 0]),
            span: None,
        }));
    }

    Ok(())
}

fn bound(layout: &Layout, table: usize, grid: &Grid, placed: &Placed, pins: &mut Pins) {
    let staged = layout.schedule().staged();
    let starts = &layout.selection().starts;

    for at in range(staged.tables()[table].loops) {
        let looped = &staged.loops()[at];

        let Some(&row) = grid.starts(at as u32).first() else {
            continue;
        };

        for index in range(looped.states) {
            let state = staged.states()[index];

            let (Start::Bound, Arg::Const(start)) = (starts[index], state.start) else {
                continue;
            };

            let value = staged.consts()[start as usize].coordinates();
            let columns = placed.values[state.node as usize];
            let node = &staged.nodes()[state.node as usize];
            let span = node.span;

            match columns.word {
                Some(column) => pins.bounds.extend((0..node.ty.limbs()).map(|limb| Bound {
                    column: column + limb,
                    row,
                    value: value[limb as usize],
                    span,
                })),
                None => {
                    let (first, count) = columns.bits;
                    pins.bounds.extend((0..count).map(|k| Bound {
                        column: first + k,
                        row,
                        value: field::bits(value, k, 1),
                        span,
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

        if !matches!(node.op, Op::Input(_)) || node.seed.kind != SeedKind::Public {
            continue;
        }

        let slot = match whole(placed.values[at]) {
            Some(column) => Some((column, schedule.row(at as u32))),
            None => streamed(layout, grid, placed, at as u32),
        };

        let unplaced = || Error::from(AssemblyFault::Unplaced("^:public")).at(node.span);

        let (column, row) = slot.ok_or_else(unplaced)?;
        for limb in 0..node.ty.limbs() {
            pins.slots.push((column + limb, row));
            pins.sites.push(node.seed.span);
        }
    }

    let mut refused: Option<(Fault, Span)> = None;

    grid.publishes(staged, &mut |at, iteration| {
        let effect = &staged.effects()[at as usize];

        if effect.args.1 > 0 {
            pins.publishes.push(at);
        }

        let base = effect
            .owner
            .map_or(0, |owner| grid.starts(owner)[iteration as usize]);

        for &arg in &staged.args()[range(effect.args)] {
            let Arg::Term(term) = arg else {
                refused = refused.or(Some((
                    AssemblyFault::Unplaced("publish").into(),
                    effect.span,
                )));
                continue;
            };

            let leaf = term.index() as u32;
            let ready = schedule.ready_in(leaf, effect.owner);

            match (column(layout, placed, leaf), ready) {
                (Some(column), Some(ready)) => {
                    for limb in 0..staged.nodes()[leaf as usize].ty.limbs() {
                        pins.slots.push((column + limb, base + ready));
                        pins.sites.push(effect.span);
                    }
                }
                (None, _) => {
                    refused = refused.or(Some((
                        AssemblyFault::Unplaced("publish").into(),
                        effect.span,
                    )))
                }
                (_, None) => {
                    refused =
                        refused.or(Some((LayoutFault::Unready("publish").into(), effect.span)))
                }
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
                sources.label(span.file),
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
fn tower(ty: Scalar, raw: Limbs) -> Limbs {
    match ty {
        Scalar::Field(tower) => Field::from_flat(tower, raw).coordinates(),
        _ => raw,
    }
}

/// Gives the type each whole column of `ty` holds, `gf128` for each half of `gf256`.
fn whole_type(ty: Scalar) -> Scalar {
    match ty {
        Scalar::Field(Tower::B256) => Scalar::Field(Tower::B128),
        _ => ty,
    }
}

/// Tells whether tape writes this pass-through holder flat,
/// which it does for field values and cells and never for
/// fixed columns, whose pins hold tower coordinates.
fn flat(staged: &Staged, holder: Holder) -> bool {
    match holder {
        Holder::Value { node, .. } => matches!(staged.nodes()[node as usize].ty, Scalar::Field(_)),
        Holder::Cells { .. } => true,
        _ => false,
    }
}

fn taken(staged: &Staged, holder: Holder) -> u32 {
    match holder {
        Holder::Value { node, .. } => width(staged.nodes()[node as usize].ty),
        Holder::Column { column } => width(staged.columns()[column as usize].ty),
        Holder::Cells { count, .. }
        | Holder::OneHot { count, .. }
        | Holder::Clock { count, .. }
        | Holder::Tail { count }
        | Holder::Zero { count } => count,
        Holder::Gate { .. } | Holder::Packed { .. } | Holder::Link { .. } => 0,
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

#[cfg(test)]
mod tests {
    use super::bus::Key;
    use super::*;
    use crate::eval::Limits;

    const SOURCE: &str = "(defn ^:table f [^u32 x] (+% x 1))\n\
                          (defcircuit c [^:secret ^u32 x]\n\
                            (loop [i 0, ^u32 a 1]\n\
                              (if (< i 2) (recur (inc i) (f (+% a x))) (publish a))))";

    fn assembled() -> Assembly {
        let mut interp = Interpreter::new(Limits::default()).unwrap();
        let mut sources = SourceMap::default();

        let file = sources.load("test.hk", SOURCE.as_bytes().to_vec()).unwrap();
        interp.load(&sources, file).unwrap();

        let assembly = interp.assemble(&sources, "c", &[]).unwrap();

        assert!(assembly.validate(0).is_ok());

        assembly
    }

    #[test]
    fn validators_refuse_at_spans() {
        let mut assembly = assembled();

        let height = assembly.sheets[0].grid.height.height;
        let at = assembly.sheets[0].bounds.0 as usize;
        let span = assembly.pins.bounds[at].span;

        assembly.pins.bounds[at].row = height;

        assert_eq!(assembly.validate(0).unwrap_err().span, Some(span));

        let mut assembly = assembled();

        let at = assembly.sheets[0].slots.0 as usize;
        let span = assembly.pins.sites[at];

        assembly.pins.slots[at].1 = height;

        assert_eq!(assembly.validate(0).unwrap_err().span, Some(span));

        let mut assembly = assembled();

        let at = range(assembly.sheets[0].pins)
            .find(|&at| {
                matches!(
                    assembly.pins.shapes[at].shape,
                    Settled::Shaped(Shape::Cadence { .. })
                )
            })
            .unwrap();

        let span = assembly.pins.shapes[at].span.or(assembly.sheets[0].defined);

        if let Settled::Shaped(Shape::Cadence { stride, .. }) = &mut assembly.pins.shapes[at].shape
        {
            *stride = 0;
        }

        assert_eq!(assembly.validate(0).unwrap_err().span, span);

        let mut assembly = assembled();

        let at = assembly.sheets[0].buses.0 as usize;
        let span = assembly.buses.endpoints[at].span;
        let Key::Column(column) = assembly.buses.keys(&assembly.buses.endpoints[at])[0] else {
            panic!("call key placed in no column");
        };

        assembly.buses.endpoints[at].selector = column;

        assert!(span.is_some());
        assert_eq!(assembly.validate(0).unwrap_err().span, span);
    }
}
