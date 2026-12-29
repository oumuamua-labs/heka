// SPDX-FileCopyrightText: 2026 Heka Developers
// SPDX-FileCopyrightText: 2026 Andrei Kochergin
// SPDX-License-Identifier: MIT OR Apache-2.0

use hekate_core::errors;
use hekate_core::trace::{ColumnType, TraceCompatibleField};
use hekate_math::{Block256, HardwareField, PackableField, TowerField};
use hekate_program::chiplet::ChipletDef;
use hekate_program::circuit::{Circuit, CircuitProgram, Col, Packed, PhysRange};
use hekate_program::permutation::{
    EMIT_RANK_LABEL, MAX_ROW_INDEX_BYTES, PermutationCheckSpec, Service, Side, Source,
};
use hekate_program::{CadenceSegment, FixedShape};

use super::ast;
use super::codec::{Code, Fault, Files, Reader, choice, record};
use super::plan::{Pin, Placed, Seat, Values};
use super::shape::{Settled, Shape, range};

const UNPLACED: errors::Error = errors::Error::InvariantViolation {
    message: "reader of a column past those its table commits",
};

const UNLABELLED: errors::Error = errors::Error::InvariantViolation {
    message: "bus key with more slots than the instance labels",
};

const UNHOOKED: errors::Error = errors::Error::InvariantViolation {
    message: "native table past the natives the program takes",
};

/// Rust side of one native table as the program takes it.
pub struct Native<F: TowerField> {
    /// Gives the bus its callers request on.
    pub service: fn() -> Service,

    /// Builds its tables in the given rows for the given count of calls.
    pub defs: fn(usize, usize) -> errors::Result<Vec<ChipletDef<F>>>,

    /// Tables `defs` builds.
    pub tables: usize,
}

/// Name of one table and the columns it commits,
/// which open its file before its constraints.
#[derive(Debug, PartialEq, Eq)]
pub struct Form<'d> {
    pub name: &'d str,
    pub entries: Vec<Entry>,
}

record!(Form<'d> { name, entries });

/// Entry of a table's expander, one call of hekate's `Circuit`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Entry {
    /// `count` columns of `ty` that constraints read whole.
    PassThrough { count: u32, ty: ColumnType },

    /// `count` columns of `ty` that constraints read bit by bit.
    ExpandBits { count: u32, ty: ColumnType },

    /// Whole view of `count` columns committed from physical column
    /// `start`, all inside one earlier entry that expands them.
    ReusePassThrough { start: u32, count: u32 },

    /// `count` bit columns.
    ControlBits { count: u32 },
}

choice!(Entry {
    0 => PassThrough { count, ty },
    1 => ExpandBits { count, ty },
    2 => ReusePassThrough { start, count },
    3 => ControlBits { count },
});

/// What the program alone takes from the file of an instance.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Wiring<'d> {
    /// Label of each slot of a bus key, by its place in the key.
    pub keys: Vec<&'d str>,

    /// Ports of each table, empty for one that a native fills.
    pub ports: Vec<Ports<'d>>,
}

record!(Wiring<'d> { keys, ports });

/// Boundaries, bus endpoints and root labels of one table.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Ports<'d> {
    pub bounds: Vec<Bound>,
    pub endpoints: Vec<Endpoint<'d>>,

    /// Labels its roots name by place.
    pub labels: Vec<&'d str>,
}

record!(Ports<'d> { bounds, endpoints, labels });

/// Constant that virtual column `column`
/// takes on row `row`, as tower coordinates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    pub column: u32,
    pub row: u32,
    pub value: u128,
}

record!(Bound { column, row, value });

/// Endpoint of one table on a bus, emitting
/// its key on the rows its selector marks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Endpoint<'d> {
    pub bus: Bus<'d>,
    pub side: Side,

    /// Virtual column whose rows of 1 emit the key.
    pub selector: u32,

    pub keys: Vec<Key>,
}

impl<'d> Endpoint<'d> {
    /// Builds the spec over the circuit's columns `cols` and gives
    /// it with the name of its bus, the slots labelled by `labels`.
    ///
    /// # Errors
    /// Native missing from `natives` or refusing the request, its key
    /// held in no column, column past `cols`, or slot past `labels`.
    pub fn spec<F: TowerField>(
        &self,
        cols: &[Col],
        natives: &[Native<F>],
        labels: &[&'static str],
    ) -> errors::Result<(&'d str, PermutationCheckSpec)> {
        let selector = placed(cols, self.selector)?.index();

        let (bus, ranked) = match self.bus {
            Bus::Table(name) => (name, true),
            Bus::Tape(name) => (name, false),
            Bus::Native(native) => {
                let service = (natives.get(native as usize).ok_or(UNHOOKED)?.service)();

                let mut values = Vec::with_capacity(self.keys.len());
                for &key in &self.keys {
                    let Key::Column(column) = key else {
                        return Err(errors::Error::Protocol {
                            protocol: service.bus_id,
                            message: "native request keyed by constant or row",
                        });
                    };

                    values.push(placed(cols, column)?.index());
                }

                return Ok((service.bus_id, service.request(&values, selector)?));
            }
        };

        let mut sources = Vec::with_capacity(self.keys.len() + 1);
        for (slot, &key) in self.keys.iter().enumerate() {
            let source = match key {
                Key::Column(column) => Source::Column(placed(cols, column)?.index()),
                Key::Constant(value) => Source::Const(value),
                Key::Row => Source::RowIndexLeBytes(MAX_ROW_INDEX_BYTES),
            };

            let label = labels.get(slot).copied().ok_or(UNLABELLED)?;
            sources.push((source, label.as_bytes()));
        }

        if ranked {
            sources.push((Source::EmitRank(self.side), EMIT_RANK_LABEL));
        }

        Ok((bus, PermutationCheckSpec::new(sources, Some(selector))))
    }
}

record!(Endpoint<'d> { bus, side, selector, keys });

/// Bus of one endpoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bus<'d> {
    /// Service of a Heka table, whose keys end on the rank of their emit.
    Table(&'d str),

    /// Service of this native, by its place among those `program` takes.
    Native(u16),

    /// Tape of the main table, whose keys take no rank.
    Tape(&'d str),
}

choice!(Bus<'d> { 0 => Table(name), 1 => Native(native), 2 => Tape(name) });

/// Slot of a bus key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Key {
    /// Value of this virtual column.
    Column(u32),

    /// One constant on every emit.
    Constant(u128),

    /// Row of the emit, which the verifier computes.
    Row,
}

choice!(Key { 0 => Column(column), 1 => Constant(value), 2 => Row });

/// Refusal of `program`, beside the table it is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused {
    /// Table the refusal is about, zero for the instance's own file.
    pub table: usize,

    pub error: errors::Error,
}

impl From<Refused> for errors::Error {
    fn from(refused: Refused) -> Self {
        refused.error
    }
}

/// Open files of one instance and the natives `program` builds it with.
struct Builder<'b, 'd, F: TowerField, L> {
    files: &'b Files<'d>,
    natives: &'b [Native<F>],
    label: L,
    placed: Placed,
    ports: Vec<Ports<'d>>,
    keys: Vec<&'static str>,
}

impl<'b, 'd, F, L> Builder<'b, 'd, F, L>
where
    F: TowerField + HardwareField + TraceCompatibleField + PackableField + From<Block256> + 'static,
    <F as PackableField>::Packed: Copy + Send + Sync,
    L: Fn(&'d str) -> &'static str,
{
    fn open(files: &'b Files<'d>, natives: &'b [Native<F>], label: L) -> Result<Self, Fault> {
        let [placed, wiring] = Reader::open(files.instance)?;
        let placed: Placed = placed.whole()?;
        let Wiring { keys, ports } = wiring.whole()?;

        let count = files.tables.len();
        if count == 0 || placed.seats.len() != count || ports.len() != count {
            return Err(Fault::Tables);
        }

        Ok(Self {
            files,
            natives,
            keys: keys.into_iter().map(&label).collect(),
            label,
            placed,
            ports,
        })
    }

    /// Builds the circuit of `table` with each
    /// table it hosts mounted in table order.
    fn hosting(&self, table: usize) -> Result<Circuit<F>, Refused> {
        let mut circuit = self
            .circuit(table)
            .map_err(|error| Refused { table, error })?;

        for (mounted, seat) in self.placed.seats.iter().enumerate() {
            if seat.host == Some(table as u32) && seat.rows > 0 {
                circuit.mount(self.chiplet(mounted)?);
            }
        }

        Ok(circuit)
    }

    fn chiplet(&self, table: usize) -> Result<ChipletDef<F>, Refused> {
        self.hosting(table)?
            .compile()
            .and_then(|program| ChipletDef::from_air(&program))
            .map_err(|error| Refused { table, error })
    }

    fn circuit(&self, table: usize) -> errors::Result<Circuit<F>> {
        let seat = &self.placed.seats[table];
        let ports = &self.ports[table];

        let [mut form, _] = Reader::open(self.files.tables[table])?;
        let Form { name, entries } = Code::read(&mut form)?;

        let mut circuit = Circuit::new(name, seat.rows as usize)?;
        let cols = columns(&mut circuit, &entries)?;

        for pin in &seat.pins {
            circuit.fix(placed(&cols, pin.column)?, shape(pin, &seat.pinned));
        }

        for bound in &ports.bounds {
            let value = F::from(bound.value);
            circuit.boundary(placed(&cols, bound.column)?, bound.row as usize, value);
        }

        if table == 0 {
            for &(column, row) in &self.placed.slots {
                circuit.publish(placed(&cols, column)?, row as usize);
            }
        }

        for endpoint in &ports.endpoints {
            let (bus, spec) = endpoint.spec(&cols, self.natives, &self.keys)?;
            circuit.bus(bus, spec);
        }

        let labels: Vec<_> = ports.labels.iter().copied().map(&self.label).collect();

        ast::replay(circuit.cs(), &mut form, &labels)?;
        form.end()?;

        Ok(circuit)
    }

    fn native(&self, native: u16, seat: &Seat) -> errors::Result<Vec<ChipletDef<F>>> {
        let native = self.natives.get(native as usize).ok_or(UNHOOKED)?;
        let defs = (native.defs)(seat.rows as usize, seat.blocks as usize)?;

        match defs.len() == native.tables {
            true => Ok(defs),
            false => Err(errors::Error::Protocol {
                protocol: (native.service)().bus_id,
                message: "tables other in count than the native declares",
            }),
        }
    }
}

/// Builds the program of one instance from its `files`, the main table with
/// each table it mounts, then every other as a chiplet in table order. `label`
/// gives each label for the life of the process, as hekate's builder keeps it.
///
/// # Errors
/// File that hkc of this version did not write whole, tables other in count
/// than the instance places, native missing, refusing or giving other count
/// of tables than it declares, or hekate's refusal of the circuit.
///
/// # Panics
/// Fixed column whose ranges reach past the values of its file.
pub fn program<'d, F>(
    files: &Files<'d>,
    natives: &[Native<F>],
    label: impl Fn(&'d str) -> &'static str,
) -> Result<CircuitProgram<F>, Refused>
where
    F: TowerField + HardwareField + TraceCompatibleField + PackableField + From<Block256> + 'static,
    <F as PackableField>::Packed: Copy + Send + Sync,
{
    let builder = Builder::open(files, natives, label).map_err(|fault| Refused {
        table: 0,
        error: fault.into(),
    })?;

    let mut main = builder.hosting(0)?;
    for (table, seat) in builder.placed.seats.iter().enumerate().skip(1) {
        if seat.rows == 0 || seat.host.is_some() {
            continue;
        }

        let Some(native) = seat.native else {
            main.attach(builder.chiplet(table)?);
            continue;
        };

        let defs = builder
            .native(native, seat)
            .map_err(|error| Refused { table, error })?;

        for def in defs {
            main.attach(def);
        }
    }

    main.compile().map_err(|error| Refused { table: 0, error })
}

/// Records `entries` in `circuit` and gives the virtual columns they make.
///
/// # Errors
/// Whole view of columns that no one entry expands.
pub fn columns<F: TowerField + HardwareField>(
    circuit: &mut Circuit<F>,
    entries: &[Entry],
) -> errors::Result<Vec<Col>> {
    let mut cols = Vec::new();
    let mut groups: Vec<(u32, Packed)> = Vec::new();
    let mut physical = 0;

    for &entry in entries {
        match entry {
            Entry::PassThrough { count, ty } => {
                cols.extend(circuit.pass_through(count as usize, ty).iter());

                physical += count;
            }
            Entry::ExpandBits { count, ty } => {
                let packed = circuit.expand_bits(count as usize, ty);
                for at in 0..count as usize {
                    cols.extend(packed.bits(at).iter());
                }

                groups.push((physical, packed));

                physical += count;
            }
            Entry::ReusePassThrough { start, count } => {
                let source = groups
                    .iter()
                    .rev()
                    .find(|&&(first, _)| first <= start)
                    .map(|(first, packed)| ((start - first) as usize, PhysRange::from(packed)))
                    .filter(|(offset, group)| offset + count as usize <= group.len())
                    .map(|(offset, group)| group.slice(offset, count as usize))
                    .ok_or(errors::Error::InvariantViolation {
                        message: "whole view of columns no expanded group commits",
                    })?;

                cols.extend(circuit.reuse_pass_through(source).iter());
            }
            Entry::ControlBits { count } => {
                cols.extend(circuit.columns(count as usize, ColumnType::Bit).iter());

                physical += count;
            }
        }
    }

    Ok(cols)
}

/// Gives the shape hekate fixes the column of `pin` to, read from `values`.
///
/// # Panics
/// Pin whose ranges reach past `values`.
pub fn shape<F: TowerField + From<Block256>>(pin: &Pin, values: &Values) -> FixedShape<F> {
    let Values { store, runs, rows } = values;

    let get = |at: u32| F::from(Block256(store.get(pin.pack, at)));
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

fn placed(cols: &[Col], column: u32) -> errors::Result<Col> {
    cols.get(column as usize).copied().ok_or(UNPLACED)
}

#[cfg(test)]
mod tests {
    use hekate_program::permutation::{BusKind, ServiceSlot};

    use super::super::codec::file;
    use super::super::plan::{Plan, Table};
    use super::*;

    fn service() -> Service {
        Service {
            bus_id: "native",
            kind: BusKind::Permutation,
            slots: vec![ServiceSlot::Value(b"x"), ServiceSlot::EmitRank],
        }
    }

    fn natives(tables: usize) -> [Native<Block256>; 1] {
        [Native {
            service,
            defs: |_, _| Ok(Vec::new()),
            tables,
        }]
    }

    fn table_file(entries: Vec<Entry>) -> Vec<u8> {
        let mut form = Vec::new();
        let mut table = Vec::new();

        Form {
            name: "app/main",
            entries,
        }
        .write(&mut form);

        ast::Constraints::default().write(&mut form);
        Table::default().write(&mut table);

        file(&form, &table)
    }

    fn instance_file() -> Vec<u8> {
        let seat = |native| Seat {
            rows: 8,
            blocks: 1,
            native,
            ..Seat::default()
        };

        let mut placed = Vec::new();
        let mut wiring = Vec::new();

        Placed {
            seats: vec![seat(None), seat(Some(0))],
            slots: Vec::new(),
        }
        .write(&mut placed);

        Wiring {
            keys: vec!["0"],
            ports: vec![Ports::default(), Ports::default()],
        }
        .write(&mut wiring);

        file(&placed, &wiring)
    }

    fn refusals(
        natives: &[Native<Block256>],
        tables: &[&[u8]],
    ) -> (Option<Refused>, Option<Fault>) {
        let instance = instance_file();
        let files = Files {
            instance: &instance,
            tables,
        };

        (
            program(&files, natives, |_| "label").err(),
            Plan::read(&files).err(),
        )
    }

    #[test]
    fn files_other_in_count_than_seats_are_refused() {
        let main = table_file(vec![Entry::ControlBits { count: 2 }]);

        let both = |fault: Fault| {
            let refused = Refused {
                table: 0,
                error: fault.into(),
            };

            (Some(refused), Some(fault))
        };

        assert_eq!(refusals(&natives(0), &[&main, &[]]), (None, None));
        assert_eq!(refusals(&natives(0), &[&main]), both(Fault::Tables));
        assert_eq!(refusals(&natives(0), &[]), both(Fault::Tables));
        assert_eq!(refusals(&natives(0), &[&[], &[]]), both(Fault::Foreign));
    }

    #[test]
    fn native_of_other_tables_than_it_declares_is_refused() {
        let main = table_file(vec![Entry::ControlBits { count: 2 }]);
        let undeclared = errors::Error::Protocol {
            protocol: "native",
            message: "tables other in count than the native declares",
        };

        for (natives, error) in [(&natives(1)[..], undeclared), (&[], UNHOOKED)] {
            assert_eq!(
                refusals(natives, &[&main, &[]]).0,
                Some(Refused { table: 1, error })
            );
        }
    }

    #[test]
    fn whole_views_stay_inside_one_expanded_group() {
        let ty = ColumnType::B8;

        let view = |start, count| {
            let mut circuit = Circuit::<Block256>::new("app/main", 8).unwrap();
            let entries = [
                Entry::ControlBits { count: 1 },
                Entry::ExpandBits { count: 2, ty },
                Entry::ExpandBits { count: 1, ty },
                Entry::ReusePassThrough { start, count },
            ];

            columns(&mut circuit, &entries).map(|cols| cols.len())
        };

        for (start, count) in [(1, 1), (1, 2), (2, 1), (3, 1)] {
            assert_eq!(view(start, count), Ok(25 + count as usize), "{start}");
        }

        for (start, count) in [(0, 1), (1, 3), (2, 2), (3, 2), (4, 1)] {
            assert!(view(start, count).is_err(), "{start} {count}");
        }
    }

    #[test]
    fn endpoints_refuse_columns_and_labels_they_lack() {
        let mut circuit = Circuit::<Block256>::new("app/main", 8).unwrap();
        let cols = columns(&mut circuit, &[Entry::ControlBits { count: 2 }]).unwrap();

        let slots = |bus, keys| {
            let endpoint = Endpoint {
                bus,
                side: Side::Request,
                selector: 0,
                keys,
            };

            endpoint
                .spec(&cols, &natives(0), &["0"])
                .map(|(name, spec)| (name, spec.sources.len()))
        };

        let (inside, outside) = (Key::Column(1), Key::Column(2));
        let table = Bus::Table("app/step::args");

        assert_eq!(slots(table, vec![inside]), Ok(("app/step::args", 2)));
        assert_eq!(slots(Bus::Tape("tape"), vec![Key::Row]), Ok(("tape", 1)));
        assert_eq!(slots(Bus::Native(0), vec![inside]), Ok(("native", 2)));

        assert_eq!(slots(table, vec![outside]), Err(UNPLACED));
        assert_eq!(slots(table, vec![inside, inside]), Err(UNLABELLED));
        assert_eq!(slots(Bus::Native(0), vec![outside]), Err(UNPLACED));
        assert_eq!(slots(Bus::Native(1), vec![inside]), Err(UNHOOKED));
        assert!(slots(Bus::Native(0), vec![Key::Row]).is_err());
    }
}
