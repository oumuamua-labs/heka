// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fmt::{self, Write as _};
use std::ptr;
use std::rc::Rc;

use heka_rt::field::Tower;
use heka_rt::plan::Plan;

use crate::eval::Interpreter;
use crate::eval::fault::{Error, Result};
use crate::eval::term::{Scalar, SeedKind};
use crate::eval::types::{self, StructType, Type};
use crate::eval::value::{Repr, Value};
use crate::project::KEYWORDS;

use super::Assembly;
use super::fault::AssemblyFault;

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

/// Rust of one instance, which `hkc build` writes under its
/// header, with the consts its functions and its callers read.
pub struct Rust<'a> {
    assembly: &'a Assembly,
    leaves: usize,
    params: Vec<Param<'a>>,
    structs: Vec<Struct<'a>>,
    published: Vec<(Value, u32)>,
    consts: String,
}

impl<'a> Rust<'a> {
    /// Gathers what printing reads, refusing at its span
    /// each parameter whose name or type has no Rust form.
    pub(super) fn new(assembly: &'a Assembly, interp: &'a Interpreter) -> Result<Self> {
        let plan = assembly
            .files
            .lend(Plan::read)
            .map_err(AssemblyFault::File)?;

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
            leaves: plan.tables[0].inputs(),
            params,
            structs,
            published,
            consts: String::new(),
        })
    }

    /// Prints `consts` above the types and functions of the instance.
    pub fn with_consts(self, consts: String) -> Self {
        Self { consts, ..self }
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

    fn structs(&self, w: &mut String, blocks: &mut Vec<Tower>) -> fmt::Result {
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
                self.ty(w, blocks, ty, Scope::Types)?;
                w.write_str(",\n")?;
            }

            w.write_str("}\n\n")?;
        }

        w.write_str("}\n\n")
    }

    fn program(&self, w: &mut String) -> fmt::Result {
        w.write_str(
            "/// Builds the circuit program whose id `heka.lock` pins for this instance.\n\
             pub fn program<F>() -> errors::Result<CircuitProgram<F>>\n\
             where\n\
             F: TowerField + HardwareField + TraceCompatibleField + PackableField + From<Block256> + 'static,\n\
             <F as PackableField>::Packed: Copy + Send + Sync,\n\
             {\n",
        )?;

        for linked in self.assembly.linked() {
            write!(w, "heka_std::check::<{}>(", linked.path)?;
            widths(w, linked.args)?;
            w.write_str(", ")?;
            widths(w, linked.results)?;
            w.write_str(")?;\n")?;
        }

        w.write_str("Ok(circuit::program(&FILES, &[")?;

        for linked in self.assembly.linked() {
            write!(
                w,
                "circuit::Native {{ service: <{0} as heka_std::NativeChiplet>::service, \
                 defs: <{0} as heka_std::NativeChiplet>::defs::<F>, \
                 tables: <{0} as heka_std::NativeChiplet>::TABLES }}, ",
                linked.path
            )?;
        }

        w.write_str("], |label| label)?)\n}\n\n")
    }

    fn instance(&self, w: &mut String, blocks: &mut Vec<Tower>) -> fmt::Result {
        let publics = self.params.iter().filter(|param| param.public);
        let rows = self.assembly.sheets[0].grid.height.height;
        let slots = self.assembly.pins.slots.len();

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
            self.ty(w, blocks, param.ty, Scope::File)?;
            w.write_str(", ")?;
        }

        for (at, (ty, _)) in self.published.iter().enumerate() {
            write!(w, "published_{at}: {}", sigil(ty))?;
            self.ty(w, blocks, ty, Scope::File)?;
            w.write_str(", ")?;
        }

        w.write_str(") -> Result<ProgramInstance<F>, fill::Error> {\n")?;

        if slots == 0 {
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

        writeln!(w, "let mut publics = Vec::with_capacity({slots});")?;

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

    fn witness(&self, w: &mut String, blocks: &mut Vec<Tower>) -> fmt::Result {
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
            self.ty(w, blocks, param.ty, Scope::File)?;
            w.write_str(", ")?;
        }

        w.write_str(") -> Result<(ProgramInstance<F>, ProgramWitness<F>), fill::Error> {\n")?;

        if self.params.is_empty() {
            w.write_str("fill::witness(&Plan::read(&FILES)?, Zeroizing::new(Vec::new()), ")?;
            self.hooks(w)?;

            return w.write_str(")\n}\n\n");
        }

        writeln!(
            w,
            "let mut leaves = Zeroizing::new(Vec::with_capacity({}));",
            self.leaves
        )?;

        for param in &self.params {
            self.flatten(w, param.ty, &param.name, borrowed(param.ty), 0, Sink::Tape)?;
        }

        w.write_str("fill::witness(&Plan::read(&FILES)?, leaves, ")?;
        self.hooks(w)?;
        w.write_str(")\n}\n\n")
    }

    fn hooks(&self, w: &mut String) -> fmt::Result {
        w.write_str("&[")?;

        for linked in self.assembly.linked() {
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

    fn ty(&self, w: &mut String, blocks: &mut Vec<Tower>, ty: &Value, scope: Scope) -> fmt::Result {
        match (&ty.0, scope) {
            (Repr::Type(Type::Struct(data)), Scope::File) => {
                write!(w, "types::{}", self.lookup(data)?.name)
            }
            (Repr::Type(Type::Struct(data)), Scope::Types) => w.write_str(&self.lookup(data)?.name),
            (Repr::Type(Type::Uint(width)), _) => {
                leaf_type(w, blocks, Leaf::of(Scalar::Word(*width)))
            }
            (Repr::Type(Type::Field(tower)), Scope::File) => {
                leaf_type(w, blocks, Leaf::Field(*tower))
            }
            (Repr::Type(Type::Field(tower)), Scope::Types) => {
                write!(w, "hekate_math::{}", block(*tower))
            }
            _ => {
                let (element, count) = types::array(ty).ok_or(fmt::Error)?;

                w.write_str("[")?;
                self.ty(w, blocks, element, scope)?;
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
}

impl fmt::Display for Rust<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut body = String::new();
        let mut blocks = Vec::new();

        self.structs(&mut body, &mut blocks)?;
        self.program(&mut body)?;
        self.instance(&mut body, &mut blocks)?;
        self.witness(&mut body, &mut blocks)?;

        f.write_str(
            "use hekate_core::errors;\n\
             use hekate_core::trace::TraceCompatibleField;\n\
             use hekate_math::{",
        )?;

        for tower in TOWERS {
            if blocks.contains(&tower) && tower != Tower::B256 {
                write!(f, "{}, ", block(tower))?;
            }
        }

        f.write_str(
            "Block256, HardwareField, PackableField, TowerField};\n\
             use hekate_program::circuit::CircuitProgram;\n\
             use hekate_program::{ProgramInstance, ProgramWitness};\n\
             use zeroize::Zeroizing;\n\n\
             use heka_rt::plan::Plan;\n\
             use heka_rt::{circuit, fill};\n\n",
        )?;

        f.write_str(&self.consts)?;
        f.write_str(&body)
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

    /// Count of published values against the slots `instance()` takes.
    Count { published: usize, slots: usize },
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

fn leaf_type(w: &mut String, blocks: &mut Vec<Tower>, leaf: Leaf) -> fmt::Result {
    match leaf {
        Leaf::Bit => w.write_str("bool"),
        Leaf::Word(width) => w.write_str(native(width)),
        Leaf::Field(tower) => {
            if !blocks.contains(&tower) {
                blocks.push(tower);
            }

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
