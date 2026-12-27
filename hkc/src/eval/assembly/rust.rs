// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fmt::{self, Write as _};
use std::ptr;
use std::rc::Rc;

use heka_rt::ast;
use heka_rt::field::{Limbs, Tower};
use heka_rt::kernel::{Gate, Index, Kernel, Lowering};
use heka_rt::plan::{self, Plan};
use heka_rt::shape::{Pack, Settled, Shape, range};
use hekate_core::trace::ColumnType;
use hekate_program::permutation::{MAX_ROW_INDEX_BYTES, Side};

use crate::eval::Interpreter;
use crate::eval::fault::{Error, Result};
use crate::eval::layout::Expansion;
use crate::eval::native::{LINKED, Linked};
use crate::eval::term::{Scalar, SeedKind};
use crate::eval::types::{self, StructType, Type};
use crate::eval::value::{Repr, Value};
use crate::project::KEYWORDS;

use super::bus::{Bus, Key, slot_label};
use super::fault::AssemblyFault;
use super::{Assembly, Pin, column_type};

/// Fields of the binary tower in degree order, the
/// order signatures import hekate-math's blocks in.
const TOWERS: [Tower; 6] = [
    Tower::B8,
    Tower::B16,
    Tower::B32,
    Tower::B64,
    Tower::B128,
    Tower::B256,
];

/// Most arguments clippy's `too_many_arguments` takes by default, past
/// which `witness()` and `instance()` carry its `allow`: their arguments
/// are the circuit's parameters and published values one for one.
const ARGUMENTS: usize = 7;

/// Rust of one instance, which `hkc build` writes under its header.
pub struct Rust<'a> {
    assembly: &'a Assembly,
    tables: Vec<Table>,
    plan: Plan<'a>,
    params: Vec<Param<'a>>,
    structs: Vec<Struct<'a>>,
    published: Vec<(Value, u32)>,
}

impl<'a> Rust<'a> {
    /// Gathers what printing reads, refusing at its span
    /// each parameter whose name or type has no Rust form.
    pub(super) fn new(assembly: &'a Assembly, interp: &'a Interpreter) -> Result<Self> {
        let mut tables = Vec::with_capacity(assembly.sheets.len());
        for table in 0..assembly.sheets.len() {
            tables.push(table_of(assembly, table)?);
        }

        let mut params = Vec::with_capacity(assembly.params().len());
        let mut structs = Vec::new();

        for (at, (ty, seed)) in assembly.params().iter().enumerate() {
            let refused = |fault| Error::from(fault).at(seed.span);

            let name = match seed.name {
                Some(name) => {
                    let rust = ident(interp.forest.name(name))
                        .ok_or_else(|| refused(AssemblyFault::RustName(name)))?;

                    if reserved(&rust) || params.iter().any(|param: &Param| param.name == rust) {
                        return Err(refused(AssemblyFault::RustClash(name)));
                    }

                    rust
                }
                None => format!("input_{at}"),
            };

            collect(interp, ty, &mut structs).map_err(refused)?;

            params.push(Param {
                name,
                ty,
                public: seed.kind == SeedKind::Public,
            });
        }

        let published = published(assembly, interp, &mut structs)?;

        Ok(Self {
            assembly,
            tables,
            plan: super::plan::lower(assembly)?,
            params,
            structs,
            published,
        })
    }

    /// Prints `witness()` of module `module` called on `inputs` and,
    /// where `published` holds the values `run` recorded, `instance()`
    /// called on the public inputs and those values. Adds to `blocks`
    /// every tower field the literals name.
    ///
    /// # Errors
    /// Input or published value its slot's type does not take, or
    /// published values other in count than the slots of `instance()`.
    pub fn calls(
        &self,
        module: &str,
        inputs: &[Value],
        published: Option<&[Value]>,
        blocks: &mut Vec<Tower>,
    ) -> core::result::Result<(String, Option<String>), Misfit> {
        if inputs.len() != self.params.len() {
            return Err(Misfit::Input(inputs.len().min(self.params.len())));
        }

        let mut witness = format!("{module}::witness::<F>(");
        for (at, (param, value)) in self.params.iter().zip(inputs).enumerate() {
            witness.push_str(sigil(param.ty));
            self.literal(&mut witness, module, param.ty, value, blocks)
                .ok_or(Misfit::Input(at))?;
            witness.push_str(", ");
        }

        witness.push(')');

        let Some(published) = published else {
            return Ok((witness, None));
        };

        let mut instance = format!("{module}::instance::<F>(");

        let publics = self.params.iter().zip(inputs).enumerate();
        for (at, (param, value)) in publics.filter(|(_, (param, _))| param.public) {
            instance.push_str(sigil(param.ty));
            self.literal(&mut instance, module, param.ty, value, blocks)
                .ok_or(Misfit::Input(at))?;
            instance.push_str(", ");
        }

        let mut kept = Vec::with_capacity(published.len());
        for (at, value) in published.iter().enumerate() {
            match leafless(value) {
                Some(true) => {}
                Some(false) => kept.push((at, value)),
                None => return Err(Misfit::Published(at)),
            }
        }

        let slots = self
            .published
            .iter()
            .map(|&(_, count)| count as usize)
            .sum();

        let short = Misfit::Count {
            published: kept.len(),
            slots,
        };

        if kept.len() != slots {
            return Err(short);
        }

        let mut values = kept.into_iter();
        for (ty, count) in &self.published {
            instance.push_str(sigil(ty));

            match count {
                1 => {
                    let (at, value) = values.next().ok_or(short)?;
                    self.literal(&mut instance, module, ty, value, blocks)
                        .ok_or(Misfit::Published(at))?;
                }
                _ => {
                    let (element, _) = types::array(ty).ok_or(short)?;

                    instance.push('[');

                    for _ in 0..*count {
                        let (at, value) = values.next().ok_or(short)?;
                        self.literal(&mut instance, module, element, value, blocks)
                            .ok_or(Misfit::Published(at))?;
                        instance.push_str(", ");
                    }

                    instance.push(']');
                }
            }

            instance.push_str(", ");
        }

        instance.push(')');

        Ok((witness, Some(instance)))
    }

    fn body(&self, w: &mut String, uses: &mut Uses) -> fmt::Result {
        self.plan(w, uses)?;

        for table in self.emitted().filter(|&at| self.linked(at).is_none()) {
            constraints(w, table, &self.tables[table].constraints)?;
        }

        self.structs(w, uses)?;
        self.program(w, uses)?;
        self.instance(w, uses)?;
        self.witness(w, uses)?;

        for table in self.emitted().filter(|&at| self.linked(at).is_none()) {
            self.table(w, uses, table)?;
        }

        Ok(())
    }

    fn plan(&self, w: &mut String, uses: &mut Uses) -> fmt::Result {
        let plan = &self.plan;

        w.write_str("const PLAN: plan::Plan<'static> = plan::Plan {\n")?;

        list(w, "tables", &plan.tables, |w, table| {
            write!(
                w,
                "plan::Table {{ rows: {}, block: {}, blocks: {}, nodes: {:?}, results: {:?}, \
                 calls: {:?}, places: {:?}, types: {:?}, pins: {:?}, pair: {}, host: {:?}, \
                 native: {:?} }}",
                table.rows,
                table.block,
                table.blocks,
                table.nodes,
                table.results,
                table.calls,
                table.places,
                table.types,
                table.pins,
                table.pair,
                table.host,
                table.native
            )
        })?;

        list(w, "nodes", &plan.nodes, |w, node| {
            node_literal(w, uses, node)
        })?;
        list(w, "args", &plan.args, |w, &arg| arg_literal(w, arg))?;

        list(w, "consts", &plan.consts, |w, constant| {
            write!(
                w,
                "plan::Const {{ value: {:?}, width: {}, field: ",
                constant.value, constant.width
            )?;
            tower_literal(w, uses, constant.field)?;
            w.write_str(" }")
        })?;

        list(w, "results", &plan.results, |w, leaf| {
            w.write_str("plan::Leaf { arg: ")?;
            arg_literal(w, leaf.arg)?;
            write!(w, ", ready: {} }}", leaf.ready)
        })?;

        list(w, "loops", &plan.loops, |w, looped| {
            write!(
                w,
                "plan::Loop {{ trip: {}, block: {}, origins: {:?}, states: {:?}, paths: {:?}, \
                 clock: {:?} }}",
                looped.trip,
                looped.block,
                looped.origins,
                looped.states,
                looped.paths,
                looped.clock
            )
        })?;

        list(w, "origins", &plan.origins, |w, origin| {
            write!(w, "{origin}")
        })?;

        list(w, "states", &plan.states, |w, state| {
            w.write_str("plan::State { start: ")?;
            arg_literal(w, state.start)?;
            w.write_str(" }")
        })?;

        list(w, "paths", &plan.paths, |w, path| {
            write!(w, "plan::Path {{ next: {:?}, gate: ", path.next)?;
            gate_literal(w, path.gate)?;
            w.write_str(" }")
        })?;

        list(w, "calls", &plan.calls, |w, call| {
            write!(w, "plan::Call {{ owner: {:?}, selector: ", call.owner)?;
            rows_literal(w, call.selector)?;
            write!(
                w,
                ", table: {}, args: {:?}, results: {:?}, row: {}, first: {}, per: {}, early: {} }}",
                call.table, call.args, call.results, call.row, call.first, call.per, call.early
            )
        })?;

        list(w, "places", &plan.places, |w, &place| {
            place_literal(w, place)
        })?;
        list(w, "types", &plan.types, |w, &ty| w.write_str(column(ty)))?;

        list(w, "pins", &plan.pins, |w, pin| {
            write!(w, "plan::Pin {{ column: {}, pack: ", pin.column)?;
            pack_literal(w, uses, pin.pack)?;
            w.write_str(", shape: ")?;
            settled_literal(w, pin.shape)?;
            w.write_str(" }")
        })?;

        values_literal(w, "pinned", &plan.pinned)?;

        list(w, "series", &plan.series, |w, series| {
            write!(w, "plan::Series {{ owner: {}, pack: ", series.owner)?;
            pack_literal(w, uses, series.pack)?;
            w.write_str(", shape: ")?;
            shape_literal(w, series.shape)?;
            write!(w, ", rides: {} }}", series.rides)
        })?;

        list(w, "clocks", &plan.clocks, |w, row| write!(w, "{row}"))?;

        list(w, "strided", &plan.strided, |w, strided| {
            write!(
                w,
                "plan::Strided {{ first: {}, base: {}, stride: {}, count: {}, binds: {:?} }}",
                strided.first, strided.base, strided.stride, strided.count, strided.binds
            )
        })?;

        list(w, "binds", &plan.binds, |w, &gate| gate_literal(w, gate))?;

        values_literal(w, "staged", &plan.staged)?;
        list(w, "slots", &plan.slots, |w, slot| write!(w, "{slot:?}"))?;

        w.write_str("};\n\n")
    }

    fn structs(&self, w: &mut String, uses: &mut Uses) -> fmt::Result {
        if self.structs.is_empty() {
            return Ok(());
        }

        w.write_str("/// Records of this instance's parameters and published values.\n")?;
        w.write_str("pub mod types {\n")?;

        for data in &self.structs {
            writeln!(
                w,
                "/// `{}`, as `instance()` and `witness()` take it.",
                data.path
            )?;
            writeln!(w, "pub struct {} {{", data.name)?;

            for ((_, ty), name) in data.ty.fields.iter().zip(&data.fields) {
                write!(w, "pub {name}: ")?;
                self.ty(w, uses, ty, Scope::Types)?;
                w.write_str(",\n")?;
            }

            w.write_str("}\n\n")?;
        }

        w.write_str("}\n\n")
    }

    fn program(&self, w: &mut String, uses: &mut Uses) -> fmt::Result {
        w.write_str(
            "/// Builds the circuit program whose id `heka.lock` pins for this instance.\n\
             pub fn program<F>() -> errors::Result<CircuitProgram<F>>\n\
             where\n\
             F: TowerField + HardwareField + TraceCompatibleField + PackableField + From<Block256> + 'static,\n\
             <F as PackableField>::Packed: Copy + Send + Sync,\n\
             {\n",
        )?;

        let schedule = self.assembly.layout.schedule();

        let mut chiplets = self
            .emitted()
            .skip(1)
            .filter(|&at| schedule.host(at).is_none())
            .peekable();

        if chiplets.peek().is_none() {
            return w.write_str("table_0::<F>()?.compile()\n}\n\n");
        }

        w.write_str("let mut main = table_0::<F>()?;\n")?;

        for table in chiplets {
            let Some(linked) = self.linked(table) else {
                uses.chiplets = true;

                writeln!(
                    w,
                    "main.attach(ChipletDef::from_air(&table_{table}::<F>()?.compile()?)?);"
                )?;

                continue;
            };

            let height = self.assembly.sheets[table].grid.height;

            write!(w, "heka_std::check::<{}>(", linked.path)?;
            widths(w, linked.args)?;
            w.write_str(", ")?;
            widths(w, linked.results)?;
            w.write_str(")?;\n")?;

            writeln!(
                w,
                "for def in <{} as heka_std::NativeChiplet>::defs::<F>({}, {})? {{\n\
                 main.attach(def);\n\
                 }}",
                linked.path, height.height, height.blocks
            )?;
        }

        w.write_str("main.compile()\n}\n\n")
    }

    fn instance(&self, w: &mut String, uses: &mut Uses) -> fmt::Result {
        let publics = self.params.iter().filter(|param| param.public);
        let rows = self.plan.tables[0].rows;

        w.write_str(
            "/// Gives the instance that proofs of this circuit are checked against,\n\
             /// public inputs then published values in slot order.\n",
        )?;

        if publics.clone().count() + self.published.len() > ARGUMENTS {
            w.write_str("#[allow(clippy::too_many_arguments)]\n")?;
        }

        w.write_str("pub fn instance<F: TowerField>(")?;

        for param in publics.clone() {
            write!(w, "{}: {}", param.name, sigil(param.ty))?;
            self.ty(w, uses, param.ty, Scope::File)?;
            w.write_str(", ")?;
        }

        for (at, (ty, _)) in self.published.iter().enumerate() {
            write!(w, "published_{at}: {}", sigil(ty))?;
            self.ty(w, uses, ty, Scope::File)?;
            w.write_str(", ")?;
        }

        w.write_str(") -> Result<ProgramInstance<F>, fill::Error> {\n")?;

        if self.plan.slots.is_empty() {
            return writeln!(w, "Ok(ProgramInstance::new({rows}, Vec::new()))\n}}\n");
        }

        let flat = !publics.clone().any(|param| looped(param.ty))
            && !self.published.iter().any(|(ty, _)| looped(ty));

        if flat {
            write!(w, "Ok(ProgramInstance::new({rows}, vec![")?;

            for param in publics {
                let borrowed = borrowed(param.ty);
                self.flatten(w, param.ty, &param.name, borrowed, 0, Sink::Listed)?;
            }

            for (at, (ty, _)) in self.published.iter().enumerate() {
                let place = format!("published_{at}");
                self.flatten(w, ty, &place, borrowed(ty), 0, Sink::Listed)?;
            }

            return w.write_str("]))\n}\n\n");
        }

        writeln!(
            w,
            "let mut publics = Vec::with_capacity({});",
            self.plan.slots.len()
        )?;

        for param in publics {
            let borrowed = borrowed(param.ty);
            self.flatten(w, param.ty, &param.name, borrowed, 0, Sink::Pushed)?;
        }

        for (at, (ty, _)) in self.published.iter().enumerate() {
            let place = format!("published_{at}");
            self.flatten(w, ty, &place, borrowed(ty), 0, Sink::Pushed)?;
        }

        writeln!(w, "Ok(ProgramInstance::new({rows}, publics))\n}}\n")
    }

    fn witness(&self, w: &mut String, uses: &mut Uses) -> fmt::Result {
        w.write_str(
            "/// Fills the trace of every table from the circuit's inputs, in\n\
             /// parameter order, and gives the instance of its public slots.\n",
        )?;

        if self.params.len() > ARGUMENTS {
            w.write_str("#[allow(clippy::too_many_arguments)]\n")?;
        }

        w.write_str("pub fn witness<F: TowerField>(")?;

        for param in &self.params {
            write!(w, "{}: {}", param.name, sigil(param.ty))?;
            self.ty(w, uses, param.ty, Scope::File)?;
            w.write_str(", ")?;
        }

        w.write_str(") -> Result<(ProgramInstance<F>, ProgramWitness<F>), fill::Error> {\n")?;

        if self.params.is_empty() {
            w.write_str("fill::fill(&PLAN, Zeroizing::new(Vec::new()), ")?;
            self.hooks(w)?;

            return w.write_str(")\n}\n\n");
        }

        let leaves = self.plan.inputs(0);

        writeln!(
            w,
            "let mut leaves = Zeroizing::new(Vec::with_capacity({leaves}));"
        )?;

        for param in &self.params {
            self.flatten(w, param.ty, &param.name, borrowed(param.ty), 0, Sink::Tape)?;
        }

        w.write_str("fill::fill(&PLAN, leaves, ")?;
        self.hooks(w)?;
        w.write_str(")\n}\n\n")
    }

    fn hooks(&self, w: &mut String) -> fmt::Result {
        w.write_str("&[")?;

        for linked in (0..self.assembly.sheets.len()).filter_map(|at| self.linked(at)) {
            write!(
                w,
                "fill::Native {{ call: <{0} as heka_std::NativeChiplet>::call, \
                 traces: <{0} as heka_std::NativeChiplet>::traces, \
                 tables: <{0} as heka_std::NativeChiplet>::TABLES }}, ",
                linked.path
            )?;
        }

        w.write_str("]")
    }

    fn table(&self, w: &mut String, uses: &mut Uses, table: usize) -> fmt::Result {
        let assembly = self.assembly;
        let sheet = &assembly.sheets[table];
        let circuit = &self.tables[table];
        let schedule = assembly.layout.schedule();

        match self
            .emitted()
            .any(|at| schedule.host(at) == Some(table as u32))
        {
            true => writeln!(
                w,
                "fn table_{table}<F>() -> errors::Result<Circuit<F>>\n\
                 where\n\
                 F: TowerField + HardwareField + TraceCompatibleField + PackableField + From<Block256> + 'static,\n\
                 <F as PackableField>::Packed: Copy + Send + Sync,\n\
                 {{"
            )?,
            false => writeln!(
                w,
                "fn table_{table}<F: TowerField + HardwareField + From<Block256>>() -> errors::Result<Circuit<F>> {{"
            )?,
        }

        writeln!(
            w,
            "let mut cx = Circuit::new({:?}, {})?;",
            sheet.name, sheet.grid.height.height
        )?;

        for (at, (expansion, _)) in assembly.layout.entries(table).enumerate() {
            match circuit.named[at] {
                true => write!(w, "let c{at} = ")?,
                false => w.write_str("let _ = ")?,
            }

            match expansion {
                Expansion::PassThrough { count, storage } => writeln!(
                    w,
                    "cx.pass_through({count}, {});",
                    column(column_type(storage))
                )?,
                Expansion::ExpandBits { count, storage } => writeln!(
                    w,
                    "cx.expand_bits({count}, {});",
                    column(column_type(storage))
                )?,
                Expansion::ReusePassThrough { count, .. } => {
                    let (group, offset) = circuit.reuses[at];

                    uses.reuse = true;

                    writeln!(
                        w,
                        "cx.reuse_pass_through(PhysRange::from(&c{group}).slice({offset}, {count}));"
                    )?
                }
                Expansion::ControlBits { count } => {
                    writeln!(w, "cx.columns({count}, ColumnType::Bit);")?
                }
            }
        }

        for &pin in &assembly.pins.shapes[range(sheet.pins)] {
            uses.fixed = true;

            w.write_str("cx.fix(")?;
            circuit.col(w, pin.column)?;
            w.write_str(", ")?;
            self.shape(w, uses, pin)?;
            w.write_str(");\n")?;
        }

        for bound in &assembly.pins.bounds[range(sheet.bounds)] {
            w.write_str("cx.boundary(")?;
            circuit.col(w, bound.column)?;
            writeln!(w, ", {}, F::from({}u128));", bound.row, bound.value)?;
        }

        for &(column, row) in &assembly.pins.slots[range(sheet.slots)] {
            w.write_str("cx.publish(")?;
            circuit.col(w, column)?;
            writeln!(w, ", {row});")?;
        }

        for endpoint in &assembly.buses.endpoints[range(sheet.buses)] {
            if let Bus::Native { at, .. } = endpoint.bus {
                writeln!(
                    w,
                    "let service = <{} as heka_std::NativeChiplet>::service();",
                    LINKED[at as usize].path
                )?;

                let Ok(columns) = assembly.buses.columns(endpoint) else {
                    return Err(fmt::Error);
                };

                w.write_str("cx.bus(service.bus_id, service.request(&[")?;

                for column in columns {
                    circuit.col(w, column)?;
                    w.write_str(".index(), ")?;
                }

                w.write_str("], ")?;
                circuit.col(w, endpoint.selector)?;
                w.write_str(".index())?);\n")?;

                continue;
            }

            uses.buses = true;

            write!(
                w,
                "cx.bus({:?}, PermutationCheckSpec::new(vec![",
                endpoint.bus.name()
            )?;

            for (slot, &key) in assembly.buses.keys(endpoint).iter().enumerate() {
                let label = slot_label(slot);
                match key {
                    Key::Column(column) => {
                        w.write_str("(Source::Column(")?;
                        circuit.col(w, column)?;
                        write!(w, ".index()), {label:?}.as_bytes()), ")?;
                    }
                    Key::Constant(value) => {
                        write!(w, "(Source::Const({value}), {label:?}.as_bytes()), ")?
                    }
                    Key::Row => write!(
                        w,
                        "(Source::RowIndexLeBytes({MAX_ROW_INDEX_BYTES}), {label:?}.as_bytes()), "
                    )?,
                }
            }

            if endpoint.bus.ranked() {
                let side = match endpoint.side {
                    Side::Request => "Request",
                    Side::Response => "Response",
                };

                uses.ranks = true;

                write!(w, "(Source::EmitRank(Side::{side}), EMIT_RANK_LABEL)")?;
            }

            w.write_str("], Some(")?;
            circuit.col(w, endpoint.selector)?;
            w.write_str(".index())));\n")?;
        }

        writeln!(w, "ast::replay(cx.cs(), &AST_{table})?;")?;

        for mounted in self
            .emitted()
            .filter(|&at| schedule.host(at) == Some(table as u32))
        {
            uses.chiplets = true;

            writeln!(
                w,
                "cx.mount(ChipletDef::from_air(&table_{mounted}::<F>()?.compile()?)?);"
            )?;
        }

        w.write_str("Ok(cx)\n}\n\n")
    }

    fn shape(&self, w: &mut String, uses: &mut Uses, pin: Pin) -> fmt::Result {
        let values = &self.assembly.pins.values;

        let get = |at: u32| values.store.get(pin.ty.pack(), at);

        match pin.shape {
            Settled::Constant([0, 0]) => w.write_str("FixedShape::Sparse(Vec::new())"),
            Settled::Constant(value) => {
                w.write_str("FixedShape::Periodic { period: 1, values: vec![")?;
                element(w, value)?;
                w.write_str("] }")
            }
            Settled::Shaped(Shape::Cadence {
                stride,
                count,
                origin,
                values: at,
            }) => {
                write!(
                    w,
                    "FixedShape::Cadence {{ stride: {stride}, count: {count}, \
                     origin: {origin}, values: vec!["
                )?;

                for value in at.0..at.0 + at.1 {
                    element(w, get(value))?;
                    w.write_str(", ")?;
                }

                w.write_str("] }")
            }
            Settled::Shaped(Shape::Segments { runs, values: at }) => {
                uses.segments = true;

                w.write_str("FixedShape::Segments(vec![")?;

                for (&(origin, count), value) in values.runs[range(runs)].iter().zip(at.0..) {
                    write!(
                        w,
                        "CadenceSegment {{ stride: 1, count: {count}, origin: {origin}, \
                         values: vec!["
                    )?;
                    element(w, get(value))?;
                    w.write_str("] }, ")?;
                }

                w.write_str("])")
            }
            Settled::Shaped(Shape::Sparse { rows, values: at }) => {
                w.write_str("FixedShape::Sparse(vec![")?;

                for (&row, value) in values.rows[range(rows)].iter().zip(at.0..) {
                    write!(w, "({row}, ")?;
                    element(w, get(value))?;
                    w.write_str("), ")?;
                }

                w.write_str("])")
            }
            Settled::Shaped(Shape::Dense(at)) => {
                w.write_str("FixedShape::Dense(vec![")?;

                for value in at.0..at.0 + at.1 {
                    element(w, get(value))?;
                    w.write_str(", ")?;
                }

                w.write_str("])")
            }
        }
    }

    fn ty(&self, w: &mut String, uses: &mut Uses, ty: &Value, scope: Scope) -> fmt::Result {
        match (&ty.0, scope) {
            (Repr::Type(Type::Struct(data)), Scope::File) => {
                write!(w, "types::{}", self.lookup(data)?.name)
            }
            (Repr::Type(Type::Struct(data)), Scope::Types) => w.write_str(&self.lookup(data)?.name),
            (Repr::Type(Type::Uint(width)), _) => {
                leaf_type(w, uses, Leaf::of(Scalar::Word(*width)))
            }
            (Repr::Type(Type::Field(tower)), Scope::File) => {
                leaf_type(w, uses, Leaf::Field(*tower))
            }
            (Repr::Type(Type::Field(tower)), Scope::Types) => {
                write!(w, "hekate_math::{}", block(*tower))
            }
            _ => {
                let (element, count) = types::array(ty).ok_or(fmt::Error)?;

                w.write_str("[")?;
                self.ty(w, uses, element, scope)?;
                write!(w, "; {count}]")
            }
        }
    }

    fn literal(
        &self,
        w: &mut String,
        module: &str,
        ty: &Value,
        value: &Value,
        blocks: &mut Vec<Tower>,
    ) -> Option<()> {
        match (&ty.0, &value.0) {
            (Repr::Type(Type::Uint(width)), Repr::Word(word)) if word.width() == *width => {
                match width {
                    1 => write!(w, "{}", word.bits() == 1).ok(),
                    _ => write!(w, "{}", word.bits()).ok(),
                }
            }
            (Repr::Type(Type::Field(tower)), Repr::Field(field)) if field.tower() == *tower => {
                let halves = (*tower == Tower::B256).then_some(Tower::B128);
                for used in [Some(*tower), halves].into_iter().flatten() {
                    if !blocks.contains(&used) {
                        blocks.push(used);
                    }
                }

                match field.coordinates() {
                    [low, high] if *tower == Tower::B256 => {
                        write!(w, "Block256::new(Block128({low}), Block128({high}))").ok()
                    }
                    [low, _] => write!(w, "{}({low})", block(*tower)).ok(),
                }
            }
            (Repr::Type(Type::Struct(data)), Repr::Record(record))
                if Rc::ptr_eq(record.ty(), data) =>
            {
                let rust = self.lookup(data).ok()?;

                write!(w, "{module}::types::{} {{ ", rust.name).ok()?;

                let fields = rust.fields.iter().zip(&data.fields).zip(record.fields());
                for ((name, (_, ty)), field) in fields {
                    write!(w, "{name}: ").ok()?;
                    self.literal(w, module, ty, field, blocks)?;
                    w.push_str(", ");
                }

                w.push('}');

                Some(())
            }
            (_, Repr::Vector(seq) | Repr::List(seq)) => {
                let (element, count) = types::array(ty)?;

                if seq.items().len() != count {
                    return None;
                }

                w.push('[');

                for item in seq.items() {
                    self.literal(w, module, element, item, blocks)?;
                    w.push_str(", ");
                }

                w.push(']');

                Some(())
            }
            _ => None,
        }
    }

    fn flatten(
        &self,
        w: &mut String,
        ty: &Value,
        place: &str,
        borrowed: bool,
        depth: usize,
        sink: Sink,
    ) -> fmt::Result {
        match &ty.0 {
            Repr::Type(Type::Uint(width)) => {
                leaf_value(w, Leaf::of(Scalar::Word(*width)), place, sink)
            }
            Repr::Type(Type::Field(tower)) => leaf_value(w, Leaf::Field(*tower), place, sink),
            Repr::Type(Type::Struct(data)) => {
                let data = self.lookup(data)?;
                for ((_, ty), name) in data.ty.fields.iter().zip(&data.fields) {
                    self.flatten(w, ty, &format!("{place}.{name}"), false, depth, sink)?;
                }

                Ok(())
            }
            _ => {
                let (element, _) = types::array(ty).ok_or(fmt::Error)?;
                let source = if borrowed {
                    place.to_owned()
                } else {
                    format!("&{place}")
                };

                writeln!(w, "for x{depth} in {source} {{")?;

                match &element.0 {
                    Repr::Type(Type::Uint(_) | Type::Field(_)) => {
                        self.flatten(w, element, &format!("*x{depth}"), false, depth + 1, sink)?
                    }
                    _ => self.flatten(w, element, &format!("x{depth}"), true, depth + 1, sink)?,
                }

                w.write_str("}\n")
            }
        }
    }

    fn lookup(&self, ty: &StructType) -> core::result::Result<&Struct<'a>, fmt::Error> {
        self.structs
            .iter()
            .find(|data| ptr::eq(data.ty, ty))
            .ok_or(fmt::Error)
    }

    fn emitted(&self) -> impl Iterator<Item = usize> + '_ {
        let sheets = &self.assembly.sheets;

        (0..sheets.len()).filter(|&table| table == 0 || sheets[table].grid.height.height > 0)
    }

    fn linked(&self, table: usize) -> Option<&'static Linked> {
        let staged = self.assembly.layout.schedule().staged();

        staged.tables()[table].native.map(|at| &LINKED[at as usize])
    }

    fn imports(&self, f: &mut fmt::Formatter<'_>, uses: &Uses) -> fmt::Result {
        f.write_str("use std::borrow::Cow;\n\n")?;
        f.write_str("use hekate_core::errors;\n")?;
        f.write_str("use hekate_core::trace::{ColumnType, TraceCompatibleField};\n")?;
        f.write_str("use hekate_math::{")?;

        for (&tower, &used) in TOWERS.iter().zip(&uses.blocks) {
            if used && tower != Tower::B256 {
                write!(f, "{}, ", block(tower))?;
            }
        }

        f.write_str("Block256, HardwareField, PackableField, TowerField};\n")?;

        if uses.chiplets {
            f.write_str("use hekate_program::chiplet::ChipletDef;\n")?;
        }

        f.write_str("use hekate_program::circuit::{Circuit, CircuitProgram")?;

        if uses.reuse {
            f.write_str(", PhysRange")?;
        }

        f.write_str("};\n")?;

        match (uses.buses, uses.ranks) {
            (false, _) => {}
            (true, false) => {
                f.write_str("use hekate_program::permutation::{PermutationCheckSpec, Source};\n")?;
            }
            (true, true) => f.write_str(
                "use hekate_program::permutation::{EMIT_RANK_LABEL, PermutationCheckSpec, Side, Source};\n",
            )?,
        }

        f.write_str("use hekate_program::{")?;

        if uses.segments {
            f.write_str("CadenceSegment, ")?;
        }

        if uses.fixed {
            f.write_str("FixedShape, ")?;
        }

        f.write_str("ProgramInstance, ProgramWitness};\n")?;
        f.write_str("use zeroize::Zeroizing;\n\n")?;
        f.write_str("use heka_rt::{ast, ")?;

        if uses.tower {
            f.write_str("field, ")?;
        }

        f.write_str("fill, ")?;

        if uses.kernel {
            f.write_str("kernel, ")?;
        }

        f.write_str("plan, shape};\n\n")
    }
}

impl fmt::Display for Rust<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut body = String::new();
        let mut uses = Uses::default();

        self.body(&mut body, &mut uses)?;
        self.imports(f, &uses)?;

        f.write_str(&body)
    }
}

/// Circuit of one table as `program()` builds it, its virtual
/// columns named through the expander entries that make them
/// and its roots as the in-process build writes them.
struct Table {
    cols: Vec<Col>,
    reuses: Vec<(u32, u32)>,
    named: Vec<bool>,
    constraints: ast::Constraints<'static>,
}

impl Table {
    fn col(&self, w: &mut String, column: u32) -> fmt::Result {
        match self.cols[column as usize] {
            Col::At { entry, offset } => write!(w, "c{entry}.at({offset})"),
            Col::Bit { entry, column, bit } => write!(w, "c{entry}.bits({column}).at({bit})"),
        }
    }
}

/// Virtual column as the handle of its expander entry reaches it.
#[derive(Clone, Copy)]
enum Col {
    /// Column `offset` of the range the entry returns.
    At { entry: u32, offset: u32 },

    /// Bit `bit` of physical column `column` of expanded group.
    Bit { entry: u32, column: u32, bit: u32 },
}

impl Col {
    fn entry(self) -> u32 {
        match self {
            Self::At { entry, .. } | Self::Bit { entry, .. } => entry,
        }
    }
}

/// Non-static parameter with its Rust name and Heka type.
struct Param<'a> {
    name: String,
    ty: &'a Value,
    public: bool,
}

/// Struct type that signatures name, with its Heka path,
/// its Rust name and its fields' Rust names in field order.
struct Struct<'a> {
    ty: &'a StructType,
    path: String,
    name: String,
    fields: Vec<String>,
}

/// Imports the printed body needs beyond those every file takes.
#[derive(Default)]
struct Uses {
    blocks: [bool; 6],
    chiplets: bool,
    buses: bool,
    ranks: bool,
    fixed: bool,
    segments: bool,
    reuse: bool,
    kernel: bool,
    tower: bool,
}

/// Scalar that signatures take, one leaf of the inputs.
#[derive(Clone, Copy)]
enum Leaf {
    Bit,
    Word(u8),
    Field(Tower),
}

impl Leaf {
    fn of(ty: Scalar) -> Self {
        match ty {
            Scalar::Word(1) => Self::Bit,
            Scalar::Word(width) => Self::Word(width),
            Scalar::Field(tower) => Self::Field(tower),
            Scalar::Int(_) => Self::Word(128),
        }
    }
}

/// Destination of one leaf, flat on the tape `witness()` fills or
/// in tower coordinates among the publics of `ProgramInstance`,
/// pushed or listed in its `vec!` when no loop interrupts them.
#[derive(Clone, Copy)]
enum Sink {
    Tape,
    Pushed,
    Listed,
}

/// Module a type prints in, the file or its `types`.
#[derive(Clone, Copy)]
enum Scope {
    File,
    Types,
}

/// Part of one vector `Rust::calls` cannot print into the call taking it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Misfit {
    /// Input at this position, its parameter's type at odds with it.
    Input(usize),

    /// Value the evaluator published at this position,
    /// at odds with the type of its slot in `instance()`.
    Published(usize),

    /// Count of values the evaluator published against the slots `instance()` takes.
    Count { published: usize, slots: usize },
}

fn table_of(assembly: &Assembly, table: usize) -> Result<Table> {
    let mut cols = Vec::new();
    let mut reuses = Vec::new();
    let mut named = Vec::new();
    let mut groups: Vec<(u32, u32)> = Vec::new();
    let mut physical = 0;

    for (at, (expansion, _)) in assembly.layout.entries(table).enumerate() {
        let entry = at as u32;
        let mut reuse = (0, 0);

        named.push(false);

        match expansion {
            Expansion::PassThrough { count, .. } | Expansion::ControlBits { count } => {
                cols.extend((0..count).map(|offset| Col::At { entry, offset }));

                physical += count;
            }
            Expansion::ExpandBits { count, storage } => {
                for column in 0..count {
                    cols.extend((0..storage.bits()).map(|bit| Col::Bit { entry, column, bit }));
                }

                groups.push((physical, entry));

                physical += count;
            }
            Expansion::ReusePassThrough { start, count } => {
                let &(first, group) = groups
                    .iter()
                    .rev()
                    .find(|&&(first, _)| first <= start)
                    .ok_or(AssemblyFault::Rust(
                        "whole view of columns no expanded group commits",
                    ))?;

                reuse = (group, start - first);
                named[group as usize] = true;

                cols.extend((0..count).map(|offset| Col::At { entry, offset }));
            }
        }

        reuses.push(reuse);
    }

    let sheet = &assembly.sheets[table];
    let pins = &assembly.pins;

    let read = pins.shapes[range(sheet.pins)]
        .iter()
        .map(|pin| pin.column)
        .chain(
            pins.bounds[range(sheet.bounds)]
                .iter()
                .map(|bound| bound.column),
        )
        .chain(
            pins.slots[range(sheet.slots)]
                .iter()
                .map(|&(column, _)| column),
        );

    for column in read {
        named[cols[column as usize].entry() as usize] = true;
    }

    for endpoint in &assembly.buses.endpoints[range(sheet.buses)] {
        named[cols[endpoint.selector as usize].entry() as usize] = true;

        for &key in assembly.buses.keys(endpoint) {
            if let Key::Column(column) = key {
                named[cols[column as usize].entry() as usize] = true;
            }
        }
    }

    Ok(Table {
        cols,
        reuses,
        named,
        constraints: super::plan::constraints(assembly, table)?,
    })
}

fn collect<'a>(
    interp: &Interpreter,
    ty: &'a Value,
    structs: &mut Vec<Struct<'a>>,
) -> core::result::Result<(), AssemblyFault> {
    match &ty.0 {
        Repr::Type(Type::Uint(_)) => Ok(()),
        Repr::Type(Type::Field(_)) => Ok(()),
        Repr::Type(Type::Struct(data)) => {
            if structs.iter().any(|known| ptr::eq(known.ty, &**data)) {
                return Ok(());
            }

            let names = &interp.forest;

            let mut fields: Vec<String> = Vec::with_capacity(data.fields.len());
            for &(field, ref ty) in &data.fields {
                let rust = ident(names.name(field)).ok_or(AssemblyFault::RustName(field))?;

                if fields.contains(&rust) {
                    return Err(AssemblyFault::RustClash(field));
                }

                fields.push(rust);

                collect(interp, ty, structs)?;
            }

            let mut name = camel(names.name(data.name));
            for arg in &data.args {
                name.push_str(&suffix(arg));
            }

            let printable = name != "Self"
                && name.starts_with(|c: char| c.is_ascii_uppercase())
                && name.chars().all(|c| c == '_' || c.is_ascii_alphanumeric());

            if !printable {
                return Err(AssemblyFault::RustName(data.name));
            }

            if structs.iter().any(|known| known.name == name) {
                return Err(AssemblyFault::RustClash(data.name));
            }

            structs.push(Struct {
                ty: data,
                path: format!("{}/{}", names.name(data.ns), names.name(data.name)),
                name,
                fields,
            });

            Ok(())
        }
        _ => match types::array(ty) {
            Some((element, _)) => collect(interp, element, structs),
            None => Err(AssemblyFault::Rust("type")),
        },
    }
}

fn published<'a>(
    assembly: &'a Assembly,
    interp: &Interpreter,
    structs: &mut Vec<Struct<'a>>,
) -> Result<Vec<(Value, u32)>> {
    let effects = assembly.layout.schedule().staged().effects();
    let runs = &assembly.pins.publishes;

    let mut published = Vec::new();
    let mut at = 0;

    while let Some(&run) = runs.get(at) {
        let count = runs[at..].iter().take_while(|&&next| next == run).count();
        let effect = &effects[run as usize];

        let refused = |fault| Error::from(fault).at(effect.span);

        let ty = effect
            .ty
            .and_then(|at| assembly.signature.published.get(at as usize))
            .ok_or_else(|| refused(AssemblyFault::Rust("published value")))?;

        collect(interp, ty, structs).map_err(refused)?;

        let grouped = match count {
            1 => ty.clone(),
            _ => Value::vector(vec![ty.clone(), Value::count(count)])
                .map_err(|_| refused(AssemblyFault::Rust("published value")))?,
        };

        published.push((grouped, count as u32));

        at += count;
    }

    Ok(published)
}

fn constraints(w: &mut String, table: usize, constraints: &ast::Constraints<'_>) -> fmt::Result {
    writeln!(
        w,
        "const AST_{table}: ast::Constraints<'static> = ast::Constraints {{"
    )?;

    list(w, "nodes", &constraints.nodes, |w, node| {
        write!(w, "ast::Node::{node:?}")
    })?;
    list(w, "terms", &constraints.terms, |w, term| {
        write!(w, "{term}")
    })?;
    list(w, "values", &constraints.values, |w, value| {
        write!(w, "{value:?}")
    })?;
    list(w, "roots", &constraints.roots, |w, root| {
        write!(w, "{root:?}")
    })?;

    w.write_str("};\n\n")
}

fn leaf_type(w: &mut String, uses: &mut Uses, leaf: Leaf) -> fmt::Result {
    match leaf {
        Leaf::Bit => w.write_str("bool"),
        Leaf::Word(width) => w.write_str(native(width)),
        Leaf::Field(tower) => {
            uses.blocks[tower as usize] = true;

            w.write_str(block(tower))
        }
    }
}

fn leaf_value(w: &mut String, leaf: Leaf, place: &str, sink: Sink) -> fmt::Result {
    let value = match leaf {
        Leaf::Bit | Leaf::Word(8 | 16 | 32 | 64) => format!("u128::from({place})"),
        Leaf::Word(width) => format!("fill::word(u128::from({place}), {width})?"),
        Leaf::Field(Tower::B256) => {
            let receiver = place.strip_prefix('*').unwrap_or(place);
            return match sink {
                Sink::Tape => writeln!(w, "leaves.extend({receiver}.to_hardware().into_raw().0);"),
                Sink::Pushed => writeln!(w, "publics.extend({receiver}.0.map(F::from));"),
                Sink::Listed => write!(w, "F::from({receiver}.0[0]), F::from({receiver}.0[1]), "),
            };
        }
        Leaf::Field(tower) => {
            let receiver = place.strip_prefix('*').unwrap_or(place);
            let coordinates = match sink {
                Sink::Tape => format!("{receiver}.to_hardware().into_raw().0"),
                Sink::Pushed | Sink::Listed => format!("{receiver}.0"),
            };

            match tower {
                Tower::B128 => coordinates,
                _ => format!("u128::from({coordinates})"),
            }
        }
    };

    match sink {
        Sink::Tape => writeln!(w, "leaves.push({value});"),
        Sink::Pushed => writeln!(w, "publics.push(F::from({value}));"),
        Sink::Listed => write!(w, "F::from({value}), "),
    }
}

fn looped(ty: &Value) -> bool {
    match &ty.0 {
        Repr::Type(Type::Uint(_) | Type::Field(_)) => false,
        Repr::Type(Type::Struct(data)) => data.fields.iter().any(|(_, ty)| looped(ty)),
        _ => true,
    }
}

fn borrowed(ty: &Value) -> bool {
    !matches!(&ty.0, Repr::Type(Type::Uint(_) | Type::Field(_)))
}

fn sigil(ty: &Value) -> &'static str {
    match borrowed(ty) {
        true => "&",
        false => "",
    }
}

fn list<T>(
    w: &mut String,
    name: &str,
    items: &[T],
    mut each: impl FnMut(&mut String, &T) -> fmt::Result,
) -> fmt::Result {
    write!(w, "{name}: Cow::Borrowed(&[")?;

    for item in items {
        each(w, item)?;
        w.write_str(", ")?;
    }

    w.write_str("]),\n")
}

fn values_literal(w: &mut String, name: &str, values: &plan::Values<'_>) -> fmt::Result {
    let store = &values.store;
    let bits = store.len(Pack::Bit);

    write!(
        w,
        "{name}: plan::Values {{ store: shape::Store::borrowed(&["
    )?;

    let mut word = 0u64;
    for at in 0..bits {
        word |= (store.get(Pack::Bit, at)[0] as u64) << (at % 64);

        if at % 64 == 63 || at + 1 == bits {
            write!(w, "{word}, ")?;

            word = 0;
        }
    }

    write!(w, "], {bits}, &[")?;

    for at in 0..store.len(Pack::Word) {
        write!(w, "{}, ", store.get(Pack::Word, at)[0])?;
    }

    w.write_str("], &[")?;

    for at in 0..store.len(Pack::Field(Tower::B8)) {
        write!(w, "{}, ", store.get(Pack::Field(Tower::B8), at)[0])?;
    }

    w.write_str("], &[")?;

    for at in 0..store.len(Pack::Field(Tower::B256)) {
        write!(w, "{:?}, ", store.get(Pack::Field(Tower::B256), at))?;
    }

    w.write_str("]), runs: Cow::Borrowed(&[")?;

    for run in values.runs.iter() {
        write!(w, "{run:?}, ")?;
    }

    w.write_str("]), rows: Cow::Borrowed(&[")?;

    for row in values.rows.iter() {
        write!(w, "{row}, ")?;
    }

    w.write_str("]) },\n")
}

fn node_literal(w: &mut String, uses: &mut Uses, node: &plan::Node) -> fmt::Result {
    w.write_str("plan::Node { op: ")?;
    op_literal(w, uses, node.op)?;
    write!(w, ", args: {:?}, width: {}, field: ", node.args, node.width)?;
    tower_literal(w, uses, node.field)?;
    write!(w, ", row: {}, scope: {:?}, guard: ", node.row, node.scope)?;
    rows_literal(w, node.guard)?;
    write!(
        w,
        ", commits: {}, values: plan::Columns {{ word: {:?}, bits: {:?} }}, \
         cells: plan::Cells {{ field: {:?}, bits: {:?} }}, define: ",
        node.commits, node.values.word, node.values.bits, node.cells.field, node.cells.bits
    )?;
    gate_literal(w, node.define)?;
    w.write_str(", copy: ")?;
    gate_literal(w, node.copy)?;
    w.write_str(", check: ")?;
    gate_literal(w, node.check)?;
    w.write_str(" }")
}

fn op_literal(w: &mut String, uses: &mut Uses, op: plan::Op) -> fmt::Result {
    match op {
        plan::Op::Input(slot) => write!(w, "plan::Op::Input({slot})"),
        plan::Op::Fixed(series) => write!(w, "plan::Op::Fixed({series})"),
        plan::Op::State(at) => write!(w, "plan::Op::State({at})"),
        plan::Op::Hint => w.write_str("plan::Op::Hint"),
        plan::Op::Stream => w.write_str("plan::Op::Stream"),
        plan::Op::Tape(at) => write!(w, "plan::Op::Tape({at})"),
        plan::Op::Returned(call) => write!(w, "plan::Op::Returned({call})"),
        plan::Op::Entry(kernel) => {
            w.write_str("plan::Op::Entry(")?;
            kernel_literal(w, uses, kernel)?;
            w.write_str(")")
        }
        plan::Op::Gather => w.write_str("plan::Op::Gather"),
        plan::Op::Commit => w.write_str("plan::Op::Commit"),
        plan::Op::Zero => w.write_str("plan::Op::Zero"),
    }
}

fn kernel_literal(w: &mut String, uses: &mut Uses, kernel: Kernel) -> fmt::Result {
    uses.kernel = true;

    w.write_str("kernel::Kernel { lowering: ")?;

    match kernel.lowering {
        Lowering::Add { checked } => write!(w, "kernel::Lowering::Add {{ checked: {checked} }}")?,
        Lowering::Sub { checked } => write!(w, "kernel::Lowering::Sub {{ checked: {checked} }}")?,
        Lowering::Negate { checked } => {
            write!(w, "kernel::Lowering::Negate {{ checked: {checked} }}")?
        }
        Lowering::Mul { checked } => write!(w, "kernel::Lowering::Mul {{ checked: {checked} }}")?,
        Lowering::Below { swap, flip } => write!(
            w,
            "kernel::Lowering::Below {{ swap: {swap}, flip: {flip} }}"
        )?,
        Lowering::Extreme { max } => write!(w, "kernel::Lowering::Extreme {{ max: {max} }}")?,
        Lowering::Equal => w.write_str("kernel::Lowering::Equal")?,
        Lowering::Gate(gate) => {
            let gate = match gate {
                Gate::And => "And",
                Gate::Or => "Or",
                Gate::Xor => "Xor",
            };

            write!(w, "kernel::Lowering::Gate(kernel::Gate::{gate})")?
        }
        Lowering::Not => w.write_str("kernel::Lowering::Not")?,
        Lowering::Index(index) => {
            w.write_str("kernel::Lowering::Index(")?;
            index_literal(w, uses, index)?;
            w.write_str(")")?
        }
        Lowering::Widen { to, into } => {
            write!(w, "kernel::Lowering::Widen {{ to: {to}, into: ")?;
            tower_literal(w, uses, into)?;
            w.write_str(" }")?
        }
        Lowering::Select => w.write_str("kernel::Lowering::Select")?,
        Lowering::FieldAdd => w.write_str("kernel::Lowering::FieldAdd")?,
        Lowering::FieldMul => w.write_str("kernel::Lowering::FieldMul")?,
        Lowering::Inverse => w.write_str("kernel::Lowering::Inverse")?,
        Lowering::Divide => w.write_str("kernel::Lowering::Divide")?,
        Lowering::Quotient { remainder } => {
            write!(w, "kernel::Lowering::Quotient {{ remainder: {remainder} }}")?
        }
        Lowering::QuotientBy { remainder, divisor } => write!(
            w,
            "kernel::Lowering::QuotientBy {{ remainder: {remainder}, divisor: {divisor} }}"
        )?,
        Lowering::Root => w.write_str("kernel::Lowering::Root")?,
    }

    write!(w, ", width: {} }}", kernel.width)
}

fn index_literal(w: &mut String, uses: &mut Uses, index: Index) -> fmt::Result {
    match index {
        Index::Shl(by) => write!(w, "kernel::Index::Shl({by})"),
        Index::Shr(by) => write!(w, "kernel::Index::Shr({by})"),
        Index::Rotl(by) => write!(w, "kernel::Index::Rotl({by})"),
        Index::Rotr(by) => write!(w, "kernel::Index::Rotr({by})"),
        Index::Bit(at) => write!(w, "kernel::Index::Bit({at})"),
        Index::Low(below) => write!(w, "kernel::Index::Low({below})"),
        Index::Slice {
            from,
            to,
            total,
            field,
        } => {
            write!(
                w,
                "kernel::Index::Slice {{ from: {from}, to: {to}, total: {total}, field: "
            )?;
            tower_literal(w, uses, field)?;
            w.write_str(" }")
        }
    }
}

fn tower_literal(w: &mut String, uses: &mut Uses, tower: Option<Tower>) -> fmt::Result {
    let Some(tower) = tower else {
        return w.write_str("None");
    };

    uses.tower = true;

    write!(w, "Some(field::Tower::{})", variant(tower))
}

fn element(w: &mut String, [low, high]: Limbs) -> fmt::Result {
    match high {
        0 => write!(w, "F::from({low}u128)"),
        _ => write!(w, "F::from(Block256([{low}, {high}]))"),
    }
}

fn pack_literal(w: &mut String, uses: &mut Uses, pack: Pack) -> fmt::Result {
    match pack {
        Pack::Bit => w.write_str("shape::Pack::Bit"),
        Pack::Word => w.write_str("shape::Pack::Word"),
        Pack::Field(tower) => {
            uses.tower = true;

            write!(w, "shape::Pack::Field(field::Tower::{})", variant(tower))
        }
    }
}

fn settled_literal(w: &mut String, settled: Settled) -> fmt::Result {
    match settled {
        Settled::Constant(value) => write!(w, "shape::Settled::Constant({value:?})"),
        Settled::Shaped(shape) => {
            w.write_str("shape::Settled::Shaped(")?;
            shape_literal(w, shape)?;
            w.write_str(")")
        }
    }
}

fn shape_literal(w: &mut String, shape: Shape) -> fmt::Result {
    match shape {
        Shape::Cadence {
            stride,
            count,
            origin,
            values,
        } => write!(
            w,
            "shape::Shape::Cadence {{ stride: {stride}, count: {count}, \
             origin: {origin}, values: {values:?} }}"
        ),
        Shape::Segments { runs, values } => write!(
            w,
            "shape::Shape::Segments {{ runs: {runs:?}, values: {values:?} }}"
        ),
        Shape::Sparse { rows, values } => write!(
            w,
            "shape::Shape::Sparse {{ rows: {rows:?}, values: {values:?} }}"
        ),
        Shape::Dense(values) => write!(w, "shape::Shape::Dense({values:?})"),
    }
}

fn rows_literal(w: &mut String, rows: plan::Rows) -> fmt::Result {
    match rows {
        plan::Rows::Every => w.write_str("plan::Rows::Every"),
        plan::Rows::Marked(series) => write!(w, "plan::Rows::Marked({series})"),
        plan::Rows::Never => w.write_str("plan::Rows::Never"),
    }
}

fn gate_literal(w: &mut String, gate: plan::Gate) -> fmt::Result {
    match gate {
        plan::Gate::Always => w.write_str("plan::Gate::Always"),
        plan::Gate::Never => w.write_str("plan::Gate::Never"),
        plan::Gate::Pin(pin) => write!(w, "plan::Gate::Pin({pin})"),
    }
}

fn arg_literal(w: &mut String, arg: plan::Arg) -> fmt::Result {
    match arg {
        plan::Arg::Node(node) => write!(w, "plan::Arg::Node({node})"),
        plan::Arg::Const(at) => write!(w, "plan::Arg::Const({at})"),
    }
}

fn place_literal(w: &mut String, place: plan::Place) -> fmt::Result {
    match place {
        plan::Place::Whole(column) => write!(w, "plan::Place::Whole({column})"),
        plan::Place::Flat(column) => write!(w, "plan::Place::Flat({column})"),
        plan::Place::Bit(column, bit) => write!(w, "plan::Place::Bit({column}, {bit})"),
    }
}

fn column(ty: ColumnType) -> &'static str {
    match ty {
        ColumnType::Bit => "ColumnType::Bit",
        ColumnType::B8 => "ColumnType::B8",
        ColumnType::B16 => "ColumnType::B16",
        ColumnType::B32 => "ColumnType::B32",
        ColumnType::B64 => "ColumnType::B64",
        ColumnType::B128 => "ColumnType::B128",
    }
}

fn variant(tower: Tower) -> &'static str {
    match tower {
        Tower::B8 => "B8",
        Tower::B16 => "B16",
        Tower::B32 => "B32",
        Tower::B64 => "B64",
        Tower::B128 => "B128",
        Tower::B256 => "B256",
    }
}

fn block(tower: Tower) -> &'static str {
    match tower {
        Tower::B8 => "Block8",
        Tower::B16 => "Block16",
        Tower::B32 => "Block32",
        Tower::B64 => "Block64",
        Tower::B128 => "Block128",
        Tower::B256 => "Block256",
    }
}

fn native(width: u8) -> &'static str {
    match width {
        0..=8 => "u8",
        9..=16 => "u16",
        17..=32 => "u32",
        33..=64 => "u64",
        _ => "u128",
    }
}

fn ident(name: &str) -> Option<String> {
    let mut ident = String::with_capacity(name.len());

    for c in name.chars() {
        match c {
            'a'..='z' | '0'..='9' | '_' => ident.push(c),
            'A'..='Z' => ident.push(c.to_ascii_lowercase()),
            '-' => ident.push('_'),
            _ => return None,
        }
    }

    match ident.as_str() {
        "" | "_" | "self" | "super" | "crate" => None,
        leading if leading.starts_with(|c: char| c.is_ascii_digit()) => None,
        keyword if KEYWORDS.contains(&keyword) => Some(format!("r#{ident}")),
        _ => Some(ident),
    }
}

fn reserved(name: &str) -> bool {
    let numbered = |prefix: &str| {
        name.strip_prefix(prefix)
            .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|byte| byte.is_ascii_digit()))
    };

    matches!(name, "leaves" | "publics") || numbered("input_") || numbered("published_")
}

fn camel(name: &str) -> String {
    let mut camel = String::with_capacity(name.len());
    for piece in name.split('-') {
        let mut chars = piece.chars();

        if let Some(first) = chars.next() {
            camel.push(first.to_ascii_uppercase());
            camel.extend(chars);
        }
    }

    camel
}

fn suffix(arg: &Value) -> String {
    match &arg.0 {
        Repr::Int(int) => int.magnitude().to_string(),
        Repr::Type(Type::Uint(width)) => format!("U{width}"),
        Repr::Type(Type::Field(tower)) => format!("Gf{}", tower.bits()),
        _ => String::new(),
    }
}

fn leafless(value: &Value) -> Option<bool> {
    let all = |values: &[Value]| {
        values.iter().try_fold(true, |all, value| {
            let leafless = leafless(value)?;

            Some(all && leafless)
        })
    };

    match &value.0 {
        Repr::Word(_) | Repr::Field(_) => Some(false),
        Repr::Vector(seq) | Repr::List(seq) => all(seq.items()),
        Repr::Record(record) => all(record.fields()),
        _ => None,
    }
}

fn widths(w: &mut String, widths: &[u8]) -> fmt::Result {
    match widths {
        [first, rest @ ..] if rest.iter().all(|width| width == first) => {
            write!(w, "&[{first}; {}]", widths.len())
        }
        _ => write!(w, "&{widths:?}"),
    }
}
