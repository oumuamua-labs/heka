// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::syntax::forest::{MAX_DEPTH, Sym};

use super::fault::{Fault, Result, Tag};
use super::value::{
    Field, Map, Repr, Static, Tower, Value, Word, depth_over, hold, keys_eq, release,
};
use super::{Interpreter, Meter};

/// What a type value denotes.
#[derive(Clone, Debug)]
pub(crate) enum Type {
    /// `(u n)`: a word of n bits, `bit` for n = 1.
    Uint(u8),

    /// A tower field, `gf8` to `gf128`.
    Field(Tower),

    /// A struct type, declared plain or instantiated from a family.
    Struct(Rc<StructType>),

    /// A struct family, which `(S args...)` instantiates.
    Family(Rc<Family>),
}

impl Type {
    pub(crate) fn depth(&self) -> u16 {
        match self {
            Self::Uint(_) | Self::Field(_) => 0,
            Self::Struct(ty) => ty.depth,
            Self::Family(family) => family.depth,
        }
    }
}

impl PartialEq for Type {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Uint(a), Self::Uint(b)) => a == b,
            (Self::Field(a), Self::Field(b)) => a == b,
            (Self::Struct(a), Self::Struct(b)) => Rc::ptr_eq(a, b),
            (Self::Family(a), Self::Family(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }
}

/// A struct type: its name, the family and arguments
/// it came from, and its fields in declaration order.
#[derive(Debug)]
pub(crate) struct StructType {
    pub(crate) ns: Sym,
    pub(crate) name: Sym,
    pub(crate) family: Option<Rc<Family>>,
    pub(crate) args: Vec<Value>,
    pub(crate) fields: Vec<(Sym, Value)>,

    depth: u16,
}

impl StructType {
    pub(crate) fn position(&self, key: &Value) -> Option<usize> {
        match key.0 {
            Repr::Keyword(name) => self.fields.iter().position(|(field, _)| *field == name),
            _ => None,
        }
    }
}

impl PartialEq for StructType {
    fn eq(&self, other: &Self) -> bool {
        core::ptr::eq(self, other)
    }
}

/// A struct family: its name and the function
/// from its parameters to its field map.
#[derive(Debug)]
pub(crate) struct Family {
    pub(crate) ns: Sym,
    pub(crate) name: Sym,
    pub(crate) fields: Value,

    instances: RefCell<Vec<Weak<StructType>>>,
    depth: u16,
}

impl Family {
    pub(crate) fn new(ns: Sym, name: Sym, fields: Value) -> Result<Rc<Self>> {
        let depth = depth_over([&fields].into_iter())?;

        Ok(Rc::new(Self {
            ns,
            name,
            fields,
            instances: RefCell::new(Vec::new()),
            depth,
        }))
    }

    /// Returns the live instance of the family on arguments equal to
    /// `args`: one instance per arguments keeps type equality identity.
    pub(crate) fn instance(
        &self,
        args: &[Value],
        meter: &mut Meter,
    ) -> Result<Option<Rc<StructType>>> {
        let candidates: Vec<Rc<StructType>> = {
            let mut instances = self.instances.borrow_mut();

            instances.retain(|instance| instance.strong_count() > 0);
            instances.iter().filter_map(Weak::upgrade).collect()
        };

        for candidate in candidates {
            if keys_eq(&candidate.args, args, meter)? {
                return Ok(Some(candidate));
            }
        }

        Ok(None)
    }

    pub(crate) fn remember(&self, instance: &Rc<StructType>) {
        self.instances.borrow_mut().push(Rc::downgrade(instance));
    }
}

/// A struct record: its type and
/// its field values in declaration order.
#[derive(Debug)]
pub(crate) struct Record {
    ty: Rc<StructType>,
    fields: Vec<Value>,
    depth: u16,
}

impl Record {
    pub(crate) fn new(ty: Rc<StructType>, fields: Vec<Value>) -> Result<Rc<Self>> {
        let depth = depth_over(fields.iter())?.max(ty.depth.saturating_add(1));

        if depth > MAX_DEPTH {
            return Err(Fault::TooDeep.into());
        }

        hold(fields.len());

        Ok(Rc::new(Self { ty, fields, depth }))
    }

    pub(crate) fn ty(&self) -> &Rc<StructType> {
        &self.ty
    }

    pub(crate) fn fields(&self) -> &[Value] {
        &self.fields
    }

    pub(crate) fn depth(&self) -> u16 {
        self.depth
    }

    pub(crate) fn get(&self, key: &Value) -> Option<&Value> {
        self.ty.position(key).map(|index| &self.fields[index])
    }
}

impl Drop for Record {
    fn drop(&mut self) {
        release(self.fields.len());
    }
}

/// Bits in order, the first one lowest: the bit face of a value.
#[derive(Default)]
struct Bits {
    words: Vec<u64>,
    len: usize,
}

impl Bits {
    fn push(&mut self, mut value: u128, width: u32) {
        let mut remaining = width;
        while remaining > 0 {
            let used = (self.len % 64) as u32;

            if used == 0 {
                self.words.push(0);
            }

            let taken = remaining.min(64 - used);
            let chunk = (value as u64) & low(taken);

            if let Some(last) = self.words.last_mut() {
                *last |= chunk << used;
            }

            value >>= taken;
            remaining -= taken;

            self.len += taken as usize;
        }
    }

    fn take(&self, offset: usize, width: u32) -> u128 {
        let mut value = 0u128;
        let mut got = 0;

        while got < width {
            let at = offset + got as usize;
            let bit = (at % 64) as u32;
            let taken = (64 - bit).min(width - got);
            let chunk = (self.words[at / 64] >> bit) & low(taken);

            value |= u128::from(chunk) << got;
            got += taken;
        }

        value
    }
}

/// The bounds of a walk over a bit face: at most `cap`
/// nodes visited, and a stop once it holds `stop` bits.
struct Walk {
    cap: usize,
    stop: usize,
    visited: usize,
}

impl Walk {
    fn new(interp: &Interpreter, stop: usize) -> Self {
        Self {
            cap: interp.limits.items,
            stop,
            visited: 0,
        }
    }
}

pub(crate) fn coerce(interp: &mut Interpreter, ty: &Value, value: Value) -> Result<Value> {
    match &ty.0 {
        Repr::Type(Type::Uint(width)) => to_word(*width, value),
        Repr::Type(Type::Field(tower)) => to_field(*tower, value),
        Repr::Type(Type::Struct(target)) => match &value.0 {
            Repr::Record(record) if record.ty() == target => Ok(value),
            Repr::Map(map) => construct(interp, target, map),
            _ => Err(mismatch(ty, &value)),
        },
        Repr::Type(Type::Family(family)) => match &value.0 {
            Repr::Record(record)
                if record
                    .ty()
                    .family
                    .as_ref()
                    .is_some_and(|other| Rc::ptr_eq(other, family)) =>
            {
                Ok(value)
            }
            _ => Err(mismatch(ty, &value)),
        },
        Repr::Vector(_) => match array(ty) {
            Some((element, count)) => {
                let items = match &value.0 {
                    Repr::List(seq) | Repr::Vector(seq) if seq.items().len() == count => {
                        seq.items().to_vec()
                    }
                    Repr::List(seq) | Repr::Vector(seq) => {
                        return Err(Fault::Length {
                            expected: count as u64,
                            got: seq.items().len() as u64,
                        }
                        .into());
                    }
                    _ => return Err(mismatch(ty, &value)),
                };

                interp.charge(count as u64)?;

                let items = items
                    .into_iter()
                    .map(|item| coerce(interp, element, item))
                    .collect::<Result<Vec<_>>>()?;

                Value::vector(items)
            }
            None => Err(Fault::NotAType(Tag::of(ty)).into()),
        },
        _ => Err(Fault::NotAType(Tag::of(ty)).into()),
    }
}

pub(crate) fn cast(interp: &mut Interpreter, ty: &Value, value: Value) -> Result<Value> {
    match (&ty.0, &value.0) {
        (Repr::Type(Type::Uint(width)), Repr::Int(_)) => to_word(*width, value),
        (Repr::Type(Type::Uint(width)), Repr::Word(word)) if word.width() <= *width => {
            Ok(Value(Repr::Word(Word::new(*width, word.bits()))))
        }
        (Repr::Type(Type::Uint(width)), Repr::Word(word)) => Err(Fault::Narrowing {
            from: Tag::Word(word.width()),
            into: Tag::Word(*width),
        }
        .into()),
        (Repr::Type(Type::Field(tower)), Repr::Int(_)) => to_field(*tower, value),
        (Repr::Type(Type::Field(tower)), Repr::Field(field)) => match field.promote(*tower) {
            Some(field) => Ok(Value(Repr::Field(field))),
            None => Err(Fault::Narrowing {
                from: Tag::Field(field.tower()),
                into: Tag::Field(*tower),
            }
            .into()),
        },
        (Repr::Type(Type::Field(tower)), Repr::Word(word)) if word.width() == 1 => Ok(Value(
            Repr::Field(Field::from_flat(*tower, u128::from(word.bits()))),
        )),
        (Repr::Type(Type::Struct(target)), Repr::Record(record)) if record.ty() == target => {
            Ok(value)
        }
        (Repr::Type(Type::Struct(target)), Repr::Map(map)) => construct(interp, target, map),
        (Repr::Type(Type::Family(_)), _) => Err(Fault::Family.into()),
        (Repr::Vector(_), Repr::List(seq) | Repr::Vector(seq)) => match array(ty) {
            Some((element, count)) if seq.items().len() == count => {
                interp.charge(count as u64)?;

                let items = seq
                    .items()
                    .iter()
                    .map(|item| cast(interp, element, item.clone()))
                    .collect::<Result<Vec<_>>>()?;

                Value::vector(items)
            }
            Some(_) => reface(interp, ty, &value),
            None => Err(Fault::NotAType(Tag::of(ty)).into()),
        },
        (Repr::Type(_) | Repr::Vector(_), _) => reface(interp, ty, &value),
        _ => Err(Fault::NotAType(Tag::of(ty)).into()),
    }
}

pub(crate) fn words(interp: &mut Interpreter, value: &Value) -> Result<Value> {
    let mut bits = Bits::default();
    let mut walk = Walk::new(interp, usize::MAX);

    face(value, &mut bits, &mut walk)?;

    interp.charge(walk.visited as u64)?;

    if bits.len % 32 != 0 {
        return Err(Fault::Argument {
            op: "words",
            expected: "a value whose bits split into 32-bit words",
            got: Tag::of(value),
        }
        .into());
    }

    let count = bits.len / 32;

    interp.allocate(count)?;

    let words = (0..count)
        .map(|index| Value(Repr::Word(Word::new(32, bits.take(index * 32, 32) as u64))))
        .collect();

    Value::vector(words)
}

pub(crate) fn bits(interp: &mut Interpreter, value: &Value) -> Result<Value> {
    let mut bits = Bits::default();
    let mut walk = Walk::new(interp, usize::MAX);

    face(value, &mut bits, &mut walk)?;

    interp.charge(walk.visited as u64)?;
    interp.allocate(bits.len)?;

    let items = (0..bits.len)
        .map(|index| Value::bit(bits.take(index, 1) == 1))
        .collect();

    Value::vector(items)
}

/// Returns bits `start` to `end` of the bit face
/// of `value` as a word, the lowest bit first.
pub(crate) fn slice(
    interp: &mut Interpreter,
    value: &Value,
    start: usize,
    end: usize,
) -> Result<Value> {
    let width = match end.checked_sub(start).map(u8::try_from) {
        Some(Ok(width @ 1..=64)) => width,
        _ => return Err(Fault::WordWidth.into()),
    };

    let bits = match &value.0 {
        Repr::Word(word) if end <= usize::from(word.width()) => u128::from(word.bits()) >> start,
        Repr::Field(field) if end <= field.tower().bits() as usize => field.coordinates() >> start,
        _ => {
            let mut face_bits = Bits::default();
            let mut walk = Walk::new(interp, end);

            face(value, &mut face_bits, &mut walk)?;

            interp.charge(walk.visited as u64)?;

            if end > face_bits.len {
                return Err(Fault::Index {
                    index: (end - 1) as u64,
                    count: face_bits.len as u64,
                }
                .into());
            }

            face_bits.take(start, u32::from(width))
        }
    };

    Ok(Value(Repr::Word(Word::new(width, bits as u64))))
}

pub(crate) fn struct_type(
    ns: Sym,
    name: Sym,
    family: Option<Rc<Family>>,
    args: Vec<Value>,
    fields: &Value,
) -> Result<Rc<StructType>> {
    let Repr::Map(map) = &fields.0 else {
        return Err(Fault::Argument {
            op: "defstruct",
            expected: "map of keywords to types",
            got: Tag::of(fields),
        }
        .into());
    };

    let mut entries = Vec::with_capacity(map.entries().len());
    for (key, ty) in map.entries() {
        let Repr::Keyword(field) = key.0 else {
            return Err(Fault::Argument {
                op: "defstruct",
                expected: "keywords that name the fields",
                got: Tag::of(key),
            }
            .into());
        };

        face_width(ty)?;
        entries.push((field, ty.clone()));
    }

    let depth = depth_over(args.iter().chain(entries.iter().map(|(_, ty)| ty)))?;

    Ok(Rc::new(StructType {
        ns,
        name,
        family,
        args,
        fields: entries,
        depth,
    }))
}

pub(crate) fn uint(width: &Static) -> Result<Value> {
    match width.unsigned() {
        Some(width @ 1..=64) => Ok(Value(Repr::Type(Type::Uint(width as u8)))),
        _ => Err(Fault::WordWidth.into()),
    }
}

/// Returns the element type and the length of an array type `[T n]`.
pub(crate) fn array(ty: &Value) -> Option<(&Value, usize)> {
    match &ty.0 {
        Repr::Vector(seq) => match seq.items() {
            [element, Value(Repr::Int(count))] => count.index().map(|count| (element, count)),
            _ => None,
        },
        _ => None,
    }
}

/// Names the word type of `width` bits as source writes it.
pub(crate) fn uint_name(width: u8) -> String {
    match width {
        1 => String::from("bit"),
        8 | 16 | 32 | 64 => format!("u{width}"),
        _ => format!("(u {width})"),
    }
}

/// Writes a static integer in decimal.
pub(crate) fn decimal(int: Static) -> String {
    match int.negative() {
        true => format!("-{}", int.magnitude()),
        false => int.magnitude().to_string(),
    }
}

fn to_word(width: u8, value: Value) -> Result<Value> {
    match &value.0 {
        Repr::Word(word) if word.width() == width => Ok(value),
        Repr::Int(int) => match Word::from_static(width, *int) {
            Some(word) => Ok(Value(Repr::Word(word))),
            None => Err(Fault::DoesNotFit {
                value: *int,
                into: Tag::Word(width),
            }
            .into()),
        },
        _ => Err(Fault::Mismatch {
            expected: Tag::Word(width),
            got: Tag::of(&value),
        }
        .into()),
    }
}

fn to_field(tower: Tower, value: Value) -> Result<Value> {
    match &value.0 {
        Repr::Field(field) if field.tower() == tower => Ok(value),
        Repr::Int(int) => match Field::from_static(tower, *int) {
            Some(field) => Ok(Value(Repr::Field(field))),
            None => Err(Fault::DoesNotFit {
                value: *int,
                into: Tag::Field(tower),
            }
            .into()),
        },
        _ => Err(Fault::Mismatch {
            expected: Tag::Field(tower),
            got: Tag::of(&value),
        }
        .into()),
    }
}

fn construct(interp: &mut Interpreter, ty: &Rc<StructType>, map: &Map) -> Result<Value> {
    for (key, _) in map.entries() {
        match key.0 {
            Repr::Keyword(field) if ty.position(key).is_none() => {
                return Err(Fault::UnknownField(field).into());
            }
            Repr::Keyword(_) => {}
            _ => {
                return Err(Fault::Argument {
                    op: "as",
                    expected: "keywords that name the fields",
                    got: Tag::of(key),
                }
                .into());
            }
        }
    }

    let mut fields = Vec::with_capacity(ty.fields.len());
    for (field, field_ty) in ty.fields.iter() {
        let key = Value(Repr::Keyword(*field));
        let value = map
            .get(&key, &mut interp.meter)?
            .cloned()
            .ok_or(Fault::MissingField(*field))?;

        fields.push(coerce(interp, field_ty, value)?);
    }

    Ok(Value(Repr::Record(Record::new(ty.clone(), fields)?)))
}

fn reface(interp: &mut Interpreter, ty: &Value, value: &Value) -> Result<Value> {
    let width = face_width(ty)?;
    let mut bits = Bits::default();
    let mut walk = Walk::new(interp, usize::MAX);

    face(value, &mut bits, &mut walk)?;

    interp.charge(walk.visited as u64)?;

    if bits.len != width {
        return Err(Fault::Width {
            value: bits.len as u64,
            ty: width as u64,
        }
        .into());
    }

    interp.charge(width as u64)?;

    let mut offset = 0;

    unface(interp, ty, &bits, &mut offset)
}

fn face(value: &Value, bits: &mut Bits, walk: &mut Walk) -> Result<()> {
    if bits.len >= walk.stop {
        return Ok(());
    }

    walk.visited += 1;

    if walk.visited > walk.cap {
        return Err(Fault::Items(walk.cap as u64).into());
    }

    match &value.0 {
        Repr::Word(word) => bits.push(u128::from(word.bits()), u32::from(word.width())),
        Repr::Field(field) => bits.push(field.coordinates(), field.tower().bits()),
        Repr::Record(record) => {
            for field in record.fields() {
                face(field, bits, walk)?;
            }
        }
        Repr::List(seq) | Repr::Vector(seq) => {
            for item in seq.items() {
                face(item, bits, walk)?;
            }
        }
        _ => return Err(Fault::NoBits(Tag::of(value)).into()),
    }

    Ok(())
}

fn face_width(ty: &Value) -> Result<usize> {
    match &ty.0 {
        Repr::Type(Type::Uint(width)) => Ok(usize::from(*width)),
        Repr::Type(Type::Field(tower)) => Ok(tower.bits() as usize),
        Repr::Type(Type::Struct(ty)) => ty.fields.iter().try_fold(0usize, |total, (_, field)| {
            total
                .checked_add(face_width(field)?)
                .ok_or(Fault::Overflow("as").into())
        }),
        Repr::Type(Type::Family(_)) => Err(Fault::Family.into()),
        Repr::Vector(_) => match array(ty) {
            Some((element, count)) => face_width(element)?
                .checked_mul(count)
                .ok_or(Fault::Overflow("as").into()),
            None => Err(Fault::NotAType(Tag::of(ty)).into()),
        },
        _ => Err(Fault::NotAType(Tag::of(ty)).into()),
    }
}

fn unface(interp: &mut Interpreter, ty: &Value, bits: &Bits, offset: &mut usize) -> Result<Value> {
    match &ty.0 {
        Repr::Type(Type::Uint(width)) => {
            let value = bits.take(*offset, u32::from(*width));

            *offset += usize::from(*width);

            Ok(Value(Repr::Word(Word::new(*width, value as u64))))
        }
        Repr::Type(Type::Field(tower)) => {
            let value = bits.take(*offset, tower.bits());

            *offset += tower.bits() as usize;

            Ok(Value(Repr::Field(Field::from_coordinates(*tower, value))))
        }
        Repr::Type(Type::Struct(target)) => {
            interp.allocate(target.fields.len())?;

            let mut fields = Vec::with_capacity(target.fields.len());
            for (_, field) in target.fields.iter() {
                fields.push(unface(interp, field, bits, offset)?);
            }

            Ok(Value(Repr::Record(Record::new(target.clone(), fields)?)))
        }
        Repr::Vector(_) => match array(ty) {
            Some((element, count)) => {
                interp.allocate(count)?;

                let mut items = Vec::with_capacity(count);
                for _ in 0..count {
                    items.push(unface(interp, element, bits, offset)?);
                }

                Value::vector(items)
            }
            None => Err(Fault::NotAType(Tag::of(ty)).into()),
        },
        _ => Err(Fault::NotAType(Tag::of(ty)).into()),
    }
}

fn mismatch(ty: &Value, value: &Value) -> super::fault::Error {
    let expected = match &ty.0 {
        Repr::Type(Type::Uint(width)) => Tag::Word(*width),
        Repr::Type(Type::Field(tower)) => Tag::Field(*tower),
        Repr::Type(Type::Struct(ty)) => Tag::Record(ty.ns, ty.name),
        Repr::Type(Type::Family(family)) => Tag::Record(family.ns, family.name),
        _ => Tag::Vector,
    };

    Fault::Mismatch {
        expected,
        got: Tag::of(value),
    }
    .into()
}

fn low(width: u32) -> u64 {
    match width {
        64.. => u64::MAX,
        _ => (1u64 << width) - 1,
    }
}
