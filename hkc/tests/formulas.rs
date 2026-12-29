// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Holds the text of `hkc ir --pass constraints` to the program and
//! the plan of its circuit. Each name must stand for the columns the plan
//! fills, and each formula must give on drawn rows what its constraint does.

use std::collections::HashMap;
use std::fs;
use std::path::Path;

use heka_rt::codec::Files;
use heka_rt::plan::{Node, Plan};
use hekate_math::{Block128, Block256, Flat, HardwareField, TowerField};
use hekate_program::constraint::ConstraintAst;
use hekate_program::{Air, Program};
use hkc::eval::assembly::Assembly;
use hkc::eval::value::Value;
use hkc::eval::{Interpreter, Limits};
use hkc::project::{Instance, Project, Static};
use hkc::source::SourceMap;
use hkc::syntax::forest::{Datum, Forest, Kind};
use hkc::syntax::reader::read;

const PROGRAMS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs");
const STD: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../heka-std/hk");

/// Circuit whose own names are ones the printer makes for other columns.
const ALIKE: &str = "(defcircuit c [^:secret ^u32 a ^:secret ^u32 a.0 ^:secret ^u32 a:0\n\
                                    ^:secret ^u32 a' ^:secret ^u32 $0 ^:secret ^gf64 gate]\n\
                       (publish (* gate gate))\n\
                       (loop [i 0, ^u32 a (+% a a.0)]\n\
                         (if (< i 4)\n\
                           (recur (inc i) (+% a (bit-xor a:0 a')))\n\
                           (publish (+% a $0)))))";

/// Circuit that reads a fixed column by one bit per value.
const TAGGED: &str = "(defcircuit c [^:secret ^u64 x]\n\
                        (loop [i 0, ^u64 a x]\n\
                          (if (< i 100)\n\
                            (recur (inc i) (+% a (nth [3 5] (rem i 2))))\n\
                            (publish a))))";

/// AIR of a built program, with two rows of drawn values
/// for its columns and what each of its roots gives on them.
struct Drawn {
    rows: [Vec<Flat<Block256>>; 2],
    labels: Vec<Option<&'static str>>,
    roots: Vec<Flat<Block256>>,
}

impl Drawn {
    fn new(ast: &ConstraintAst<Block256>, width: usize) -> Self {
        let rows: [Vec<_>; 2] =
            [0, 1].map(|row| (0..width).map(|column| draw(row, column)).collect());

        Self {
            labels: ast.labels.clone(),
            roots: ast.evaluate(&rows[0], &rows[1]),
            rows,
        }
    }
}

/// Place of one printed table in the program, by the certificate.
#[derive(Clone, Copy)]
struct Seat {
    air: usize,
    columns: usize,
    roots: usize,
    native: bool,
}

/// One table as the text prints it, with the column each name
/// stands for and the value of each name and numbered piece.
struct Table<'a> {
    forest: &'a Forest,
    air: &'a Drawn,

    /// Nodes of every table in the staged graph's order, each with its word.
    nodes: &'a [(Node, Option<&'a str>)],

    seat: Seat,
    columns: HashMap<String, usize>,
    values: HashMap<String, Flat<Block256>>,
    roots: usize,
}

impl<'a> Table<'a> {
    fn new(
        forest: &'a Forest,
        airs: &'a [Drawn],
        nodes: &'a [(Node, Option<&'a str>)],
        seat: Seat,
    ) -> Self {
        Self {
            forest,
            air: &airs[seat.air],
            nodes,
            seat,
            columns: HashMap::new(),
            values: HashMap::new(),
            roots: 0,
        }
    }

    fn bind(&mut self, record: &[Datum]) {
        let (forest, nodes) = (self.forest, self.nodes);
        let name = symbol(forest, record[1]);

        let mut node = None;
        let mut runs = Vec::new();

        for &part in &record[2..] {
            let Kind::List(part) = forest.kind(part) else {
                continue;
            };

            let (face, first, count) = match *forest.items(part) {
                [face, first, count] => (
                    symbol(forest, face),
                    number(forest, first),
                    number(forest, count),
                ),
                [origin, at] => {
                    if symbol(forest, origin) == "node" {
                        node = Some(&nodes[number(forest, at)]);
                    }

                    continue;
                }
                _ => panic!("{name}"),
            };

            runs.push((face, first));

            for at in 0..count {
                let ending = match (face, count, at) {
                    ("word", 1, _) => String::new(),
                    ("word", _, 0) => String::from(":lo"),
                    ("word", ..) => String::from(":hi"),
                    ("bits", ..) => format!(":{at}"),
                    ("cell", 1, _) => String::from(":cell"),
                    ("cell", _, 0) => String::from(":cell-lo"),
                    ("cell", ..) => String::from(":cell-hi"),
                    ("cells", ..) => format!(":c{at}"),
                    ("hot", ..) => format!(":h{at}"),
                    (face, ..) => panic!("{face}"),
                };

                self.column(format!("{name}{ending}"), first + at);
            }
        }

        let Some((node, word)) = node else {
            return;
        };

        assert_eq!(runs, filled(node), "{name}");

        if let Some(word) = word {
            let rest = name.strip_prefix(word);
            let number = rest.and_then(|rest| rest.strip_prefix('.'));

            assert!(
                rest == Some("") || number.is_some_and(|number| number.parse::<u32>().is_ok()),
                "{name} for {word}"
            );
        }
    }

    fn column(&mut self, name: String, column: usize) {
        for (row, mark) in self.air.rows.iter().zip(["", "'"]) {
            self.define(format!("{name}{mark}"), row[self.seat.columns + column]);
        }

        self.columns.insert(name, column);
    }

    fn define(&mut self, name: String, value: Flat<Block256>) {
        assert!(!self.values.contains_key(&name), "{name}");

        self.values.insert(name, value);
    }

    fn root(&mut self, record: &[Datum]) {
        let forest = self.forest;
        let at = self.seat.roots + self.roots;

        let &[_, label, .., formula] = record else {
            panic!("root of {} items", record.len());
        };

        let Kind::Str(printed) = forest.kind(label) else {
            panic!("{}", forest.display(label));
        };

        if let Some(label) = self.air.labels[at] {
            assert_eq!(forest.text(printed), label);
        }

        assert_eq!(
            self.value(formula),
            self.air.roots[at],
            "{}",
            forest.display(formula)
        );

        self.roots += 1;
    }

    fn value(&self, datum: Datum) -> Flat<Block256> {
        let forest = self.forest;
        match forest.kind(datum) {
            Kind::Symbol(_) => self.values[symbol(forest, datum)],
            Kind::Int(int) => Block256::from(int.magnitude()).to_hardware(),
            Kind::Vector(halves) => {
                let halves = forest.items(halves);
                let [low, high] = [halves[0], halves[1]].map(|half| match forest.kind(half) {
                    Kind::Int(int) => Block128(int.magnitude()),
                    _ => panic!("{}", forest.display(half)),
                });

                Block256::new(low, high).to_hardware()
            }
            Kind::List(items) => {
                let items = forest.items(items);
                let terms = items[1..].iter().map(|&term| self.value(term));

                match symbol(forest, items[0]) {
                    "+" => terms.fold(Block256::ZERO.to_hardware(), |sum, term| sum + term),
                    "*" => terms.fold(Block256::ONE.to_hardware(), |product, term| product * term),
                    op => panic!("{op}"),
                }
            }
            _ => panic!("{}", forest.display(datum)),
        }
    }

    fn agree(&self, plain: &[Datum], named: &[Datum]) -> bool {
        plain.len() == named.len()
            && plain
                .iter()
                .zip(named)
                .all(|(&plain, &named)| self.agrees(plain, named))
    }

    fn agrees(&self, plain: Datum, named: Datum) -> bool {
        let forest = self.forest;
        match (forest.kind(plain), forest.kind(named)) {
            (Kind::Int(_), Kind::Symbol(_)) => {
                let column = self.columns.get(symbol(forest, named));

                column == Some(&number(forest, plain))
            }
            (Kind::Vector(plain), Kind::Vector(named)) | (Kind::List(plain), Kind::List(named)) => {
                self.agree(forest.items(plain), forest.items(named))
            }
            _ => forest.equal(plain, named),
        }
    }
}

fn check(interp: &Interpreter, sources: &SourceMap, assembly: &Assembly) {
    let program = assembly.build::<Block256>(interp).unwrap();
    let chiplets = program.chiplet_defs().unwrap();

    let mut airs = vec![Drawn::new(&program.constraint_ast(), program.num_columns())];
    airs.extend(
        chiplets
            .iter()
            .map(|chiplet| Drawn::new(chiplet.ast(), Air::<Block256>::num_columns(chiplet))),
    );

    let tables: Vec<&[u8]> = assembly.table_files().map(|(_, file)| file).collect();

    let plan = Plan::read(&Files {
        instance: assembly.instance_file(),
        tables: &tables,
    })
    .unwrap();

    let mut texts = SourceMap::default();
    let mut forest = Forest::default();

    let [stage, certificate, plain, named] = [
        assembly.staged().render(interp, sources).unwrap(),
        assembly.certificate().to_string(),
        assembly.render().to_string(),
        assembly.formulas(interp).unwrap().to_string(),
    ]
    .map(|text| {
        let file = texts.load("text", text.into_bytes()).unwrap();
        read(&mut forest, &texts, file).unwrap()
    });

    let forest = &forest;

    let words = stage
        .iter()
        .map(|&item| vector(forest, item))
        .filter(|record| matches!(forest.kind(record[0]), Kind::Int(_)))
        .map(|record| word(forest, record));

    let lowered = plan.tables.iter().flat_map(|table| &table.nodes).copied();
    let nodes: Vec<(Node, Option<&str>)> = lowered.zip(words).collect();

    let mut seats = certificate.iter().filter_map(|&item| seat(forest, item));
    let mut plain = plain.iter().map(|&item| vector(forest, item));
    let mut tables: Vec<Table<'_>> = Vec::new();

    for item in named {
        let record = vector(forest, item);
        let kind = keyword(forest, record[0]);

        if kind == "table" {
            tables.push(Table::new(forest, &airs, &nodes, seats.next().unwrap()));
        }

        let table = tables.last_mut().unwrap();
        let shown = match kind {
            "value" | "fixed" | "clock" | "gate" | "link" | "tail" | "zero" => {
                table.bind(record);
                continue;
            }
            "let" => {
                let value = table.value(record[2]);
                table.define(symbol(forest, record[1]).to_owned(), value);
                continue;
            }
            "root" => {
                table.root(record);
                &record[..record.len() - 1]
            }
            _ => record,
        };

        assert!(
            table.agree(plain.next().unwrap(), shown),
            "{}",
            forest.display(item)
        );
    }

    assert!(plain.next().is_none());
    assert!(seats.next().is_none());

    for (at, air) in airs.iter().enumerate() {
        let here = || tables.iter().filter(|table| table.seat.air == at);

        if here().any(|table| !table.seat.native) {
            let columns: usize = here().map(|table| table.columns.len()).sum();
            let roots: usize = here().map(|table| table.roots).sum();

            assert_eq!((columns, roots), (air.rows[0].len(), air.roots.len()));
        }
    }
}

/// Runs of columns that `node` fills, each by its face and first column.
fn filled(node: &Node) -> Vec<(&'static str, usize)> {
    let Node { values, cells, .. } = node;

    let bits = match values.bits {
        (first, 1) if values.word.is_none() => Some(("word", first)),
        (first, 1..) => Some(("bits", first)),
        _ => None,
    };

    [
        values.word.map(|first| ("word", first)),
        bits,
        cells.field.map(|first| ("cell", first)),
        (cells.bits.1 > 0).then_some(("cells", cells.bits.0)),
    ]
    .into_iter()
    .flatten()
    .map(|(face, first)| (face, first as usize))
    .collect()
}

/// Word that `record` of the staged graph gives its node,
/// none for the result of a call, which goes by the callee.
fn word<'a>(forest: &'a Forest, record: &[Datum]) -> Option<&'a str> {
    let op = match forest.kind(record[1]) {
        Kind::List(op) => forest.items(op),
        _ => &record[1..2],
    };

    match (symbol(forest, op[0]), op) {
        ("input" | "state" | "hint", _) => {
            let seed = vector(forest, record[record.len() - 1]);
            match forest.kind(seed[1]) {
                Kind::Symbol(name) => Some(forest.name(name)),
                _ => None,
            }
        }
        ("prim", &[_, name]) => match symbol(forest, name) {
            "/" => Some("div"),
            name => Some(name),
        },
        ("select", _) => Some("if"),
        ("stream" | "gather", _) => Some("nth"),
        ("commit", _) => Some("commit"),
        _ => None,
    }
}

fn seat(forest: &Forest, item: Datum) -> Option<Seat> {
    let record = vector(forest, item);
    match (keyword(forest, record[0]), record) {
        ("native", &[_, _, air, ..]) => Some(Seat {
            air: number(forest, air),
            columns: 0,
            roots: 0,
            native: true,
        }),
        ("table", &[_, _, air, offsets, ..]) => {
            let offsets = vector(forest, offsets);

            Some(Seat {
                air: number(forest, air),
                columns: number(forest, offsets[0]),
                roots: number(forest, offsets[1]),
                native: false,
            })
        }
        ("table", _) => panic!("{}", forest.display(item)),
        _ => None,
    }
}

fn vector(forest: &Forest, datum: Datum) -> &[Datum] {
    match forest.kind(datum) {
        Kind::Vector(items) => forest.items(items),
        _ => panic!("{}", forest.display(datum)),
    }
}

fn keyword(forest: &Forest, datum: Datum) -> &str {
    match forest.kind(datum) {
        Kind::Keyword(name) => forest.name(name),
        _ => panic!("{}", forest.display(datum)),
    }
}

fn symbol(forest: &Forest, datum: Datum) -> &str {
    match forest.kind(datum) {
        Kind::Symbol(name) => forest.name(name),
        _ => panic!("{}", forest.display(datum)),
    }
}

fn number(forest: &Forest, datum: Datum) -> usize {
    match forest.kind(datum) {
        Kind::Int(int) => int.magnitude().try_into().unwrap(),
        _ => panic!("{}", forest.display(datum)),
    }
}

fn draw(row: u8, column: usize) -> Flat<Block256> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(&[row]).update(&column.to_le_bytes());

    let digest = *hasher.finalize().as_bytes();
    let (halves, _) = digest.as_chunks::<16>();
    let [low, high] = [halves[0], halves[1]].map(|half| Block128(u128::from_le_bytes(half)));

    Block256::new(low, high).to_hardware()
}

fn suite() -> Vec<Instance> {
    let manifest = fs::read_to_string(Path::new(PROGRAMS).join("Cargo.toml")).unwrap();
    let manifest: toml::Table = manifest.parse().unwrap();

    manifest["package"]["metadata"]["heka"]["instance"]
        .clone()
        .try_into()
        .unwrap()
}

fn assembled(project: &Project, instance: &Instance) -> (Interpreter, SourceMap, Assembly) {
    let mut interp = Interpreter::new(Limits::default()).unwrap();
    let mut sources = SourceMap::default();

    let statics: Vec<Static> = instance
        .statics
        .iter()
        .map(|entry| match entry {
            Static::Source(text) => text.clone(),
            Static::File { file } => fs::read_to_string(Path::new(PROGRAMS).join(file)).unwrap(),
        })
        .map(Static::Source)
        .collect();

    let loaded = project
        .load_circuit(&mut interp, &mut sources, &instance.circuit, &statics)
        .unwrap();

    let values: Vec<Value> = loaded.into_iter().map(|loaded| loaded.value).collect();
    let assembly = interp
        .assemble(&sources, &instance.circuit, &values)
        .unwrap();

    (interp, sources, assembly)
}

fn compiled(source: &str) -> (Interpreter, SourceMap, Assembly) {
    let mut interp = Interpreter::new(Limits::default()).unwrap();
    let mut sources = SourceMap::default();

    let file = sources.load("test.hk", source.into()).unwrap();
    interp.load(&sources, file).unwrap();

    let assembly = interp.assemble(&sources, "c", &[]).unwrap();

    (interp, sources, assembly)
}

#[test]
fn suite_formulas_match_program() {
    let project = Project::new(&[PROGRAMS, STD]).unwrap();
    for instance in &suite() {
        let (interp, sources, assembly) = assembled(&project, instance);
        check(&interp, &sources, &assembly);
    }
}

#[test]
fn fib_prints() {
    let project = Project::new(&[PROGRAMS, STD]).unwrap();
    let instances = suite();

    let fib = instances.iter().find(|instance| instance.name == "fib");
    let (interp, _, assembly) = assembled(&project, fib.unwrap());

    let carries: String = (1..31)
        .map(|at| {
            let last = at - 1;
            format!(
                "[:root \"+% app/fib.hk:10:24\" :entry :always 2 \
                 (+ +%:c{at} (* (+ a:{at} +%:c{last}) (+ b:{at} +%:c{last})) +%:c{last})]\n"
            )
        })
        .collect();

    let shifted: String = (0..31)
        .map(|at| match 2u64 << at {
            weight @ ..10 => format!(" (* {weight} +%:c{at})"),
            weight => format!(" (* {weight:#x} +%:c{at})"),
        })
        .collect();

    assert_eq!(
        assembly.formulas(&interp).unwrap().to_string(),
        format!(
            "[:table app.fib/fib 11 1 16]\n\
             [:value a (node 0) \"app/fib.hk:8:20\" (word 96 1) (bits 0 32)]\n\
             [:value b (node 1) \"app/fib.hk:8:30\" (word 97 1) (bits 32 32)]\n\
             [:value +% (node 2) \"app/fib.hk:10:24\" (cells 64 31)]\n\
             [:gate gate (selector 0) (word 98 1)]\n\
             [:tail tail (word 95 1)]\n\
             [:root \"+% app/fib.hk:10:24\" :entry :always 2 (+ +%:c0 (* a:0 b:0))]\n\
             {carries}\
             [:root \"tail app.fib/fib\" :tail :always 1 tail]\n\
             [:root \"transition app/fib.hk:8:3\" :transition (bit gate) 2 (* gate (+ a' b))]\n\
             [:root \"transition app/fib.hk:8:3\" :transition (bit gate) 2 \
             (* gate (+ b' a b{shifted}))]\n\
             [:fix gate (cadence 1 15 0 [1])]\n\
             [:boundary a 0 0]\n\
             [:boundary b 0 1]\n\
             [:slot 0 b 10]\n"
        )
    );
}

#[test]
fn alike_names_stay_apart() {
    let (interp, sources, assembly) = compiled(ALIKE);
    check(&interp, &sources, &assembly);
}

#[test]
fn one_hot_columns_named() {
    let (interp, sources, assembly) = compiled(TAGGED);
    let text = assembly.formulas(&interp).unwrap().to_string();

    assert!(text.contains("(hot "), "{text}");

    check(&interp, &sources, &assembly);
}
