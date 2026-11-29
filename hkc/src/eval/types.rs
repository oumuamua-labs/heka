// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::borrow::Cow;
use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::rt::field::{self, Limbs, Tower};
use crate::source::Span;
use crate::syntax::forest::{MAX_DEPTH, Sym};

use super::fault::{Fault, Result, Tag};
use super::term::{Op, Scalar, Term};
use super::value::{
    Field, Kind, Map, Repr, Static, Value, Word, depth_over, hold, keys_eq, release,
};
use super::{Interpreter, Meter, check};

/// What a type value denotes.
#[derive(Clone, Debug)]
pub(crate) enum Type {
    /// `(u n)`: a word of n bits, `bit` for n = 1.
    Uint(u8),

    /// A tower field, `gf8` to `gf256`.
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
    terms: bool,
}

impl Record {
    pub(crate) fn new(ty: Rc<StructType>, fields: Vec<Value>) -> Result<Rc<Self>> {
        let depth = depth_over(fields.iter())?.max(ty.depth.saturating_add(1));

        if depth > MAX_DEPTH {
            return Err(Fault::TooDeep.into());
        }

        let terms = fields.iter().any(Value::holds_term);

        hold(fields.len());

        Ok(Rc::new(Self {
            ty,
            fields,
            depth,
            terms,
        }))
    }

    pub(crate) fn terms(&self) -> bool {
        self.terms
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

/// Bits in order, the first one lowest: the bit face of a value,
/// with every leaf under it when the value holds a term.
struct Bits<'a> {
    words: Vec<u64>,
    len: usize,
    pieces: Option<Vec<Piece<'a>>>,
}

impl<'a> Bits<'a> {
    fn new(value: &Value) -> Self {
        Self {
            words: Vec::new(),
            len: 0,
            pieces: value.holds_term().then(Vec::new),
        }
    }

    fn leaf(&mut self, leaf: &'a Value, raw: Limbs, width: u32) {
        if let Some(pieces) = &mut self.pieces {
            pieces.push(Piece {
                start: self.len,
                width,
                leaf,
            });
        }

        self.push(raw, width);
    }

    fn word(
        &self,
        interp: &mut Interpreter,
        offset: usize,
        width: u8,
        span: Span,
    ) -> Result<Value> {
        match self.term(interp, offset, Scalar::Word(width), u32::from(width), span) {
            Some(term) => term,
            None => of_bits(Scalar::Word(width), self.take(offset, u32::from(width))),
        }
    }

    fn element(
        &self,
        interp: &mut Interpreter,
        offset: usize,
        tower: Tower,
        span: Span,
    ) -> Result<Value> {
        match self.term(interp, offset, Scalar::Field(tower), tower.bits(), span) {
            Some(term) => term,
            None => of_bits(Scalar::Field(tower), self.take(offset, tower.bits())),
        }
    }

    /// Returns what the bits from `offset` hold when a term lies under
    /// them: the term where it spans them exactly, else a term slicing
    /// every leaf under them; `None` where only static bits lie there.
    fn term(
        &self,
        interp: &mut Interpreter,
        offset: usize,
        ty: Scalar,
        width: u32,
        span: Span,
    ) -> Option<Result<Value>> {
        let pieces = self.pieces.as_deref()?;
        let end = offset + width as usize;
        let first = pieces.partition_point(|piece| piece.start + piece.width as usize <= offset);
        let count = pieces[first..]
            .iter()
            .take_while(|piece| piece.start < end)
            .count();

        let window = &pieces[first..first + count];

        if !window.iter().any(|piece| piece.leaf.term().is_some()) {
            return None;
        }

        if let [piece] = window
            && piece.start == offset
            && piece.width == width
            && piece.leaf.term().is_some_and(|term| term.ty == ty)
        {
            return Some(Ok(piece.leaf.clone()));
        }

        let base = window.first().map_or(offset, |piece| piece.start);
        let (from, to) = (Value::count(offset - base), Value::count(end - base));

        let sliced = match window {
            [piece] => check::derived(
                interp,
                Op::Prim("slice"),
                ty,
                span,
                &[piece.leaf, &from, &to],
            ),
            _ => {
                let mut operands = Vec::with_capacity(window.len() + 2);
                operands.extend(window.iter().map(|piece| piece.leaf));
                operands.push(&from);
                operands.push(&to);

                check::derived(interp, Op::Prim("slice"), ty, span, &operands)
            }
        };

        Some(sliced)
    }

    fn push(&mut self, value: Limbs, width: u32) {
        let low = width.min(128);

        self.push_bits(value[0], low);
        self.push_bits(value[1], width - low);
    }

    fn push_bits(&mut self, mut value: u128, width: u32) {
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

    fn take(&self, offset: usize, width: u32) -> Limbs {
        let low = width.min(128);

        [
            self.take_bits(offset, low),
            self.take_bits(offset + low as usize, width - low),
        ]
    }

    fn take_bits(&self, offset: usize, width: u32) -> u128 {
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

/// A leaf of a bit face holding a term: where
/// its bits start, how many, and the leaf.
struct Piece<'a> {
    start: usize,
    width: u32,
    leaf: &'a Value,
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
    if let Repr::Term(term) = value.0
        && let Some(inputs) = check::ops::input(interp, ty, term)?
    {
        return Ok(inputs);
    }

    match &ty.0 {
        Repr::Type(Type::Uint(width)) => to_word(interp, *width, value),
        Repr::Type(Type::Field(tower)) => to_field(interp, *tower, value),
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
                        seq.items()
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

                let mut coerced = Vec::with_capacity(count);
                for item in items {
                    coerced.push(coerce(interp, element, item.clone())?);
                }

                Value::vector(coerced)
            }
            None => Err(Fault::NotAType(Tag::of(ty)).into()),
        },
        _ => Err(Fault::NotAType(Tag::of(ty)).into()),
    }
}

pub(crate) fn cast(
    interp: &mut Interpreter,
    ty: &Value,
    value: Value,
    span: Span,
) -> Result<Value> {
    let value = check::resolved(interp, value);

    if let (Repr::Type(Type::Uint(_) | Type::Field(_)), Some(kind)) = (&ty.0, value.kind()) {
        return convert(interp, ty, value, kind, span);
    }

    match (&ty.0, &value.0) {
        (Repr::Type(Type::Struct(target)), Repr::Record(record)) if record.ty() == target => {
            Ok(value)
        }
        (Repr::Type(Type::Struct(target)), Repr::Map(map)) => construct(interp, target, map),
        (Repr::Type(Type::Family(_)), _) => Err(Fault::Family.into()),
        (Repr::Vector(_), Repr::List(seq) | Repr::Vector(seq)) => match array(ty) {
            Some((element, count)) if seq.items().len() == count => {
                interp.charge(count as u64)?;

                let mut items = Vec::with_capacity(count);
                for item in seq.items() {
                    items.push(cast(interp, element, item.clone(), span)?);
                }

                Value::vector(items)
            }
            Some(_) => reface(interp, ty, &value, span),
            None => Err(Fault::NotAType(Tag::of(ty)).into()),
        },
        (Repr::Type(_) | Repr::Vector(_), _) => reface(interp, ty, &value, span),
        _ => Err(Fault::NotAType(Tag::of(ty)).into()),
    }
}

pub(crate) fn words(interp: &mut Interpreter, value: &Value, span: Span) -> Result<Value> {
    let mut bits = Bits::new(value);
    let mut walk = Walk::new(interp, usize::MAX);

    face(value, &mut bits, &mut walk)?;

    interp.charge(walk.visited as u64)?;

    if !bits.len.is_multiple_of(32) {
        return Err(Fault::Argument {
            op: "words",
            expected: "a value whose bits split into 32-bit words",
            got: Tag::of(value),
        }
        .into());
    }

    let count = bits.len / 32;

    interp.allocate(count)?;

    let mut words = Vec::with_capacity(count);
    for index in 0..count {
        words.push(bits.word(interp, index * 32, 32, span)?);
    }

    Value::vector(words)
}

pub(crate) fn bits(interp: &mut Interpreter, value: &Value, span: Span) -> Result<Value> {
    let mut bits = Bits::new(value);
    let mut walk = Walk::new(interp, usize::MAX);

    face(value, &mut bits, &mut walk)?;

    interp.charge(walk.visited as u64)?;
    interp.allocate(bits.len)?;

    let mut items = Vec::with_capacity(bits.len);
    for index in 0..bits.len {
        items.push(bits.word(interp, index, 1, span)?);
    }

    Value::vector(items)
}

/// Returns bits `start` to `end` of the bit face
/// of `value` as a word, the lowest bit first.
pub(crate) fn slice(
    interp: &mut Interpreter,
    value: &Value,
    start: usize,
    end: usize,
    span: Span,
) -> Result<Value> {
    let width = slice_width(start, end)?;

    if let Repr::List(seq) | Repr::Vector(seq) = &value.0
        && !value.holds_term()
        && let Some(bits) = window(interp, seq.items(), start, u32::from(width))
    {
        return bits.and_then(|bits| of_bits(Scalar::Word(width), bits));
    }

    match &value.0 {
        Repr::Word(word) if end <= usize::from(word.width()) => {
            Ok(Value(Repr::Word(Word::new(width, word.bits() >> start))))
        }
        Repr::Field(field) if end <= field.tower().bits() as usize => {
            let bits = field::bits(field.coordinates(), start as u32, u32::from(width));

            Ok(Value(Repr::Word(Word::new(width, bits as u64))))
        }
        _ => {
            let mut face_bits = Bits::new(value);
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

            face_bits.word(interp, start, width, span)
        }
    }
}

/// Returns the width of the word that bits `start` to `end` slice
/// to, refusing empty slices and ones wider than 64 bits.
pub(crate) fn slice_width(start: usize, end: usize) -> Result<u8> {
    match end.checked_sub(start).map(u8::try_from) {
        Some(Ok(width @ 1..=64)) => Ok(width),
        _ => Err(Fault::WordWidth.into()),
    }
}

/// Reads `width` bits, at most 256, from bit `start` of `leaves` laid
/// end to end, the first lowest, as the bit face of vectors lays them.
/// Returns `None` at leaves before the end that are not words or fields.
pub(crate) fn window(
    interp: &mut Interpreter,
    leaves: &[Value],
    start: usize,
    width: u32,
) -> Option<Result<Limbs>> {
    let end = start + width as usize;

    let mut bits = [0u128; 2];
    let mut offset = 0;
    let mut visited = 1;

    for leaf in leaves {
        if offset >= end {
            break;
        }

        let (raw, size) = match &leaf.0 {
            Repr::Word(word) => ([u128::from(word.bits()), 0], usize::from(word.width())),
            Repr::Field(field) => (field.coordinates(), field.tower().bits() as usize),
            _ => return None,
        };

        let (from, to) = (offset.max(start), (offset + size).min(end));

        let mut at = from;
        while at < to {
            let chunk = (to - at).min(128);
            let read = field::bits(raw, (at - offset) as u32, chunk as u32);

            field::place(&mut bits, read, (at - start) as u32, chunk as u32);

            at += chunk;
        }

        offset += size;
        visited += 1;
    }

    if let Err(error) = interp.charge(visited) {
        return Some(Err(error));
    }

    match offset >= end {
        true => Some(Ok(bits)),
        false => Some(Err(Fault::Index {
            index: (end - 1) as u64,
            count: offset as u64,
        }
        .into())),
    }
}

/// Returns the value of type `ty` whose bit face is `bits`, the
/// lowest first. Field elements read their bits as tower coordinates.
pub(crate) fn of_bits(ty: Scalar, bits: Limbs) -> Result<Value> {
    match ty {
        Scalar::Word(width) => Ok(Value(Repr::Word(Word::new(width, bits[0] as u64)))),
        Scalar::Field(tower) => Ok(Value(Repr::Field(Field::from_coordinates(tower, bits)))),
        Scalar::Int(_) => Err(Fault::NoBits(Tag::Int).into()),
    }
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

/// Returns the type of a word or field scalar, none for an integer.
pub(crate) fn scalar(ty: Scalar) -> Option<Value> {
    match ty {
        Scalar::Word(width) => Some(Value(Repr::Type(Type::Uint(width)))),
        Scalar::Field(tower) => Some(Value(Repr::Type(Type::Field(tower)))),
        Scalar::Int(_) => None,
    }
}

/// Returns the type of a value built of terms, sequences and
/// records, none for an empty sequence or one of mixed items.
pub(crate) fn of(value: &Value) -> Option<Value> {
    match &value.0 {
        Repr::Term(term) => scalar(term.ty),
        Repr::Vector(seq) | Repr::List(seq) => {
            let items = seq.items();
            let element = of(items.first()?)?;

            for item in &items[1..] {
                if !same(&of(item)?, &element) {
                    return None;
                }
            }

            Value::vector(vec![element, Value::count(items.len())]).ok()
        }
        Repr::Record(record) => Some(Value(Repr::Type(Type::Struct(Rc::clone(record.ty()))))),
        _ => None,
    }
}

/// Names the word type of `width` bits as source writes it.
pub(crate) fn uint_name(width: u8) -> Cow<'static, str> {
    match width {
        1 => Cow::Borrowed("bit"),
        8 => Cow::Borrowed("u8"),
        16 => Cow::Borrowed("u16"),
        32 => Cow::Borrowed("u32"),
        64 => Cow::Borrowed("u64"),
        _ => Cow::Owned(format!("(u {width})")),
    }
}

/// Writes a static integer in decimal.
pub(crate) fn decimal(int: Static) -> String {
    match int.negative() {
        true => format!("-{}", int.magnitude()),
        false => int.magnitude().to_string(),
    }
}

/// Builds a value of type `ty` from its leaves in declaration
/// order, each word or field element the one `leaf` gives.
pub(crate) fn build(
    interp: &mut Interpreter,
    ty: &Value,
    leaf: &mut dyn FnMut(&mut Interpreter, Scalar) -> Result<Value>,
) -> Result<Value> {
    match &ty.0 {
        Repr::Type(Type::Uint(width)) => leaf(interp, Scalar::Word(*width)),
        Repr::Type(Type::Field(tower)) => leaf(interp, Scalar::Field(*tower)),
        Repr::Type(Type::Struct(target)) => {
            interp.allocate(target.fields.len())?;

            let mut fields = Vec::with_capacity(target.fields.len());
            for (_, field) in target.fields.iter() {
                fields.push(build(interp, field, leaf)?);
            }

            Ok(Value(Repr::Record(Record::new(target.clone(), fields)?)))
        }
        Repr::Type(Type::Family(_)) => Err(Fault::Family.into()),
        Repr::Vector(_) => match array(ty) {
            Some((element, count)) => {
                interp.allocate(count)?;

                let mut items = Vec::with_capacity(count);
                for _ in 0..count {
                    items.push(build(interp, element, leaf)?);
                }

                Value::vector(items)
            }
            None => Err(Fault::NotAType(Tag::of(ty)).into()),
        },
        _ => Err(Fault::NotAType(Tag::of(ty)).into()),
    }
}

fn to_word(interp: &mut Interpreter, width: u8, value: Value) -> Result<Value> {
    match (&value.0, value.kind()) {
        (_, Some(Kind::Word(have))) if have == width => Ok(value),
        (Repr::Int(int), _) => match Word::from_static(width, *int) {
            Some(word) => Ok(Value(Repr::Word(word))),
            None => Err(Fault::DoesNotFit {
                value: *int,
                into: Tag::Word(width),
            }
            .into()),
        },
        (
            Repr::Term(
                term @ Term {
                    ty: Scalar::Int(var),
                    ..
                },
            ),
            _,
        ) => check::ops::width(interp, *term, *var, Scalar::Word(width)),
        _ => Err(Fault::Mismatch {
            expected: Tag::Word(width),
            got: Tag::of(&value),
        }
        .into()),
    }
}

fn to_field(interp: &mut Interpreter, tower: Tower, value: Value) -> Result<Value> {
    match (&value.0, value.kind()) {
        (_, Some(Kind::Field(have))) if have == tower => Ok(value),
        (Repr::Int(int), _) => match Field::from_static(tower, *int) {
            Some(field) => Ok(Value(Repr::Field(field))),
            None => Err(Fault::DoesNotFit {
                value: *int,
                into: Tag::Field(tower),
            }
            .into()),
        },
        (
            Repr::Term(
                term @ Term {
                    ty: Scalar::Int(var),
                    ..
                },
            ),
            _,
        ) => check::ops::width(interp, *term, *var, Scalar::Field(tower)),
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

fn convert(
    interp: &mut Interpreter,
    ty: &Value,
    value: Value,
    kind: Kind,
    span: Span,
) -> Result<Value> {
    match (&ty.0, kind) {
        (Repr::Type(Type::Uint(width)), Kind::Int) => to_word(interp, *width, value),
        (Repr::Type(Type::Uint(width)), Kind::Word(have)) if have <= *width => {
            widened(interp, Scalar::Word(*width), value, span)
        }
        (Repr::Type(Type::Uint(width)), Kind::Word(have)) => Err(Fault::Narrowing {
            from: Tag::Word(have),
            into: Tag::Word(*width),
        }
        .into()),
        (Repr::Type(Type::Field(tower)), Kind::Int) => to_field(interp, *tower, value),
        (Repr::Type(Type::Field(tower)), Kind::Field(have)) if have.bits() <= tower.bits() => {
            widened(interp, Scalar::Field(*tower), value, span)
        }
        (Repr::Type(Type::Field(tower)), Kind::Field(have)) => Err(Fault::Narrowing {
            from: Tag::Field(have),
            into: Tag::Field(*tower),
        }
        .into()),
        (Repr::Type(Type::Field(tower)), Kind::Word(1)) => {
            widened(interp, Scalar::Field(*tower), value, span)
        }
        _ => reface(interp, ty, &value, span),
    }
}

fn widened(interp: &mut Interpreter, ty: Scalar, value: Value, span: Span) -> Result<Value> {
    match (&value.0, ty) {
        (Repr::Word(word), Scalar::Word(width)) => {
            Ok(Value(Repr::Word(Word::new(width, word.bits()))))
        }
        (Repr::Word(bit), Scalar::Field(tower)) => Ok(Value(Repr::Field(Field::from_flat(
            tower,
            [u128::from(bit.bits()), 0],
        )))),
        (Repr::Field(field), Scalar::Field(tower)) => match field.promote(tower) {
            Some(field) => Ok(Value(Repr::Field(field))),
            None => Err(Fault::Narrowing {
                from: Tag::Field(field.tower()),
                into: Tag::Field(tower),
            }
            .into()),
        },
        (Repr::Term(term), _) if term.ty == ty => Ok(value),
        (Repr::Term(_), _) => check::derived(interp, Op::Prim("as"), ty, span, &[&value]),
        _ => Err(Fault::Mismatch {
            expected: Kind::of(ty).tag(),
            got: Tag::of(&value),
        }
        .into()),
    }
}

fn reface(interp: &mut Interpreter, ty: &Value, value: &Value, span: Span) -> Result<Value> {
    let width = face_width(ty)?;

    let mut bits = Bits::new(value);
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

    build(interp, ty, &mut |interp, scalar| {
        let at = offset;
        match scalar {
            Scalar::Word(width) => {
                offset += usize::from(width);

                bits.word(interp, at, width, span)
            }
            Scalar::Field(tower) => {
                offset += tower.bits() as usize;

                bits.element(interp, at, tower, span)
            }
            Scalar::Int(_) => Err(Fault::NoBits(Tag::Int).into()),
        }
    })
}

fn face<'a>(value: &'a Value, bits: &mut Bits<'a>, walk: &mut Walk) -> Result<()> {
    if bits.len >= walk.stop {
        return Ok(());
    }

    walk.visited += 1;

    if walk.visited > walk.cap {
        return Err(Fault::Items(walk.cap as u64).into());
    }

    match &value.0 {
        Repr::Word(word) => bits.leaf(value, [u128::from(word.bits()), 0], u32::from(word.width())),
        Repr::Field(field) => bits.leaf(value, field.coordinates(), field.tower().bits()),
        Repr::Term(Term {
            ty: Scalar::Word(width),
            ..
        }) => bits.leaf(value, [0, 0], u32::from(*width)),
        Repr::Term(Term {
            ty: Scalar::Field(tower),
            ..
        }) => bits.leaf(value, [0, 0], tower.bits()),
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

fn same(a: &Value, b: &Value) -> bool {
    match (&a.0, &b.0) {
        (Repr::Type(a), Repr::Type(b)) => a == b,
        _ => match (array(a), array(b)) {
            (Some((x, n)), Some((y, m))) => n == m && same(x, y),
            _ => false,
        },
    }
}
