// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use core::cmp::Ordering;
use core::fmt;
use core::ops::Deref;
use std::cell::Cell;
use std::rc::Rc;

use hekate_math::{
    Block8, Block16, Block32, Block64, Block128, Flat, FlatPromote, HardwareField, PackableField,
};

use crate::source::Span;
use crate::syntax::forest::{MAX_DEPTH, Sym};

use super::Meter;
use super::builtins::Builtin;
use super::expr::LambdaId;
use super::fault::{Fault, Result, Tag};
use super::term::{Scalar, Term};
use super::types::{Record, Type};

/// Reads the bits a hekate-math field type holds,
/// the inverse of its `From<u128>`.
trait Raw: HardwareField {
    fn raw(self) -> u128;
}

macro_rules! impl_raw {
    ($($block:ty),*) => {
        $(
            impl Raw for $block {
                fn raw(self) -> u128 {
                    u128::from(self.0)
                }
            }
        )*
    };
}

impl_raw!(Block8, Block16, Block32, Block64, Block128);

thread_local! {
    /// Counts the cells of the values alive on this thread.
    static LIVE: Cell<u64> = const { Cell::new(0) };
}

/// A Heka value: an integer, a word, a field element,
/// a collection, a function, a type or a struct record.
#[derive(Clone, Debug)]
pub struct Value(pub(crate) Repr);

impl Value {
    pub(crate) const NIL: Value = Value(Repr::Nil);

    /// Returns the width and the bits of a word,
    /// `true` and `false` among them.
    pub fn word(&self) -> Option<(u8, u64)> {
        match &self.0 {
            Repr::Word(word) => Some((word.width, word.bits)),
            _ => None,
        }
    }

    /// Returns the tower coordinates of a field element.
    pub fn field(&self) -> Option<u128> {
        match &self.0 {
            Repr::Field(field) => Some(field.coordinates()),
            _ => None,
        }
    }

    /// Returns the items of a list or a vector.
    pub fn items(&self) -> Option<&[Value]> {
        match &self.0 {
            Repr::List(seq) | Repr::Vector(seq) => Some(seq.items()),
            _ => None,
        }
    }

    pub(crate) fn bit(on: bool) -> Self {
        Self(Repr::Word(Word::new(1, u64::from(on))))
    }

    pub(crate) fn int(value: Static) -> Self {
        Self(Repr::Int(value))
    }

    pub(crate) fn count(count: usize) -> Self {
        Self(Repr::Int(Static::new(false, count as u128)))
    }

    pub(crate) fn list(items: Vec<Value>) -> Result<Self> {
        Ok(Self(Repr::List(Seq::new(items, None)?)))
    }

    pub(crate) fn vector(items: Vec<Value>) -> Result<Self> {
        Ok(Self(Repr::Vector(Seq::new(items, None)?)))
    }

    pub(crate) fn func(function: Function) -> Self {
        Self(Repr::Fn(Rc::new(function)))
    }

    pub(crate) fn is_nil(&self) -> bool {
        matches!(self.0, Repr::Nil)
    }

    /// Tells whether a condition holds, as `test` reads it,
    /// refusing a bit term where a condition decides structure.
    pub(crate) fn truth(&self) -> Result<bool> {
        match self.test()? {
            Truth::Known(holds) => Ok(holds),
            Truth::Term(_) => Err(Fault::Decides(Tag::of(self)).into()),
        }
    }

    /// Reads a condition: `nil` and the zero bit are false,
    /// a bit term decides it per row, a number wider than
    /// a bit is refused, and any other value is true.
    pub(crate) fn test(&self) -> Result<Truth> {
        match &self.0 {
            Repr::Nil => Ok(Truth::Known(false)),
            Repr::Word(Word { width: 1, bits }) => Ok(Truth::Known(*bits == 1)),
            Repr::Term(
                term @ Term {
                    ty: Scalar::Word(1),
                    ..
                },
            ) => Ok(Truth::Term(*term)),
            Repr::Int(_) | Repr::Word(_) | Repr::Field(_) | Repr::Term(_) => {
                Err(Fault::Condition(Tag::of(self)).into())
            }
            _ => Ok(Truth::Known(true)),
        }
    }

    /// Returns the kind of a number or a term.
    pub(crate) fn kind(&self) -> Option<Kind> {
        match &self.0 {
            Repr::Int(_) => Some(Kind::Int),
            Repr::Word(word) => Some(Kind::Word(word.width())),
            Repr::Field(field) => Some(Kind::Field(field.tower())),
            Repr::Term(term) => Some(Kind::of(term.ty)),
            _ => None,
        }
    }

    pub(crate) fn depth(&self) -> u16 {
        match &self.0 {
            Repr::List(seq) | Repr::Vector(seq) => seq.0.depth,
            Repr::Map(map) => map.0.depth,
            Repr::Set(set) => set.0.depth,
            Repr::Fn(function) => function.depth(),
            Repr::Type(ty) => ty.depth(),
            Repr::Record(record) => record.depth(),
            Repr::Nil
            | Repr::Int(_)
            | Repr::Word(_)
            | Repr::Field(_)
            | Repr::Str(_)
            | Repr::Keyword(_)
            | Repr::Symbol(_)
            | Repr::Term(_) => 0,
        }
    }

    pub(crate) fn term(&self) -> Option<Term> {
        match self.0 {
            Repr::Term(term) => Some(term),
            _ => None,
        }
    }

    /// Tells whether the value holds a term anywhere inside,
    /// which every container answers from a flag its builder set.
    pub(crate) fn holds_term(&self) -> bool {
        match &self.0 {
            Repr::Term(_) => true,
            Repr::List(seq) | Repr::Vector(seq) => seq.0.terms,
            Repr::Map(map) => map.0.terms,
            Repr::Record(record) => record.terms(),
            _ => false,
        }
    }
}

/// What a value is, with its contents.
#[derive(Clone, Debug)]
pub(crate) enum Repr {
    /// `nil`.
    Nil,

    /// A static integer: a literal or the result of static arithmetic.
    Int(Static),

    /// A word of one to 64 bits; the 1-bit words are `false` and `true`.
    Word(Word),

    /// An element of a binary tower field.
    Field(Field),

    /// A string.
    Str(Rc<Text>),

    /// A keyword, named without its leading `:`.
    Keyword(Sym),

    /// A symbol.
    Symbol(Symbol),

    /// A list, which every sequence function returns.
    List(Seq),

    /// A vector.
    Vector(Seq),

    /// A map in insertion order.
    Map(Map),

    /// A set in insertion order.
    Set(Set),

    /// A function.
    Fn(Rc<Function>),

    /// A type.
    Type(Type),

    /// A struct record: a struct type and the values of its fields.
    Record(Rc<Record>),

    /// A scalar only a check meets, unknown until the circuit runs.
    Term(Term),
}

/// A static integer: a sign and a 128-bit magnitude, with zero never negative.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Static {
    negative: bool,
    lo: u64,
    hi: u64,
}

impl Static {
    pub(crate) const ZERO: Static = Static {
        negative: false,
        lo: 0,
        hi: 0,
    };

    pub(crate) fn new(negative: bool, magnitude: u128) -> Self {
        Self {
            negative: negative && magnitude != 0,
            lo: magnitude as u64,
            hi: (magnitude >> 64) as u64,
        }
    }

    pub(crate) fn negative(self) -> bool {
        self.negative
    }

    pub(crate) fn magnitude(self) -> u128 {
        (u128::from(self.hi) << 64) | u128::from(self.lo)
    }

    pub(crate) fn unsigned(self) -> Option<u128> {
        (!self.negative).then(|| self.magnitude())
    }

    pub(crate) fn index(self) -> Option<usize> {
        self.unsigned()
            .and_then(|value| usize::try_from(value).ok())
    }

    pub(crate) fn neg(self) -> Self {
        Self::new(!self.negative, self.magnitude())
    }

    pub(crate) fn add(self, other: Self) -> Option<Self> {
        let (a, b) = (self.magnitude(), other.magnitude());

        match (self.negative == other.negative, a >= b) {
            (true, _) => Some(Self::new(self.negative, a.checked_add(b)?)),
            (false, true) => Some(Self::new(self.negative, a - b)),
            (false, false) => Some(Self::new(other.negative, b - a)),
        }
    }

    pub(crate) fn sub(self, other: Self) -> Option<Self> {
        self.add(other.neg())
    }

    pub(crate) fn mul(self, other: Self) -> Option<Self> {
        let magnitude = self.magnitude().checked_mul(other.magnitude())?;

        Some(Self::new(self.negative != other.negative, magnitude))
    }

    pub(crate) fn quot(self, other: Self) -> Option<Self> {
        let magnitude = self.magnitude().checked_div(other.magnitude())?;

        Some(Self::new(self.negative != other.negative, magnitude))
    }

    pub(crate) fn rem(self, other: Self) -> Option<Self> {
        let magnitude = self.magnitude().checked_rem(other.magnitude())?;

        Some(Self::new(self.negative, magnitude))
    }

    pub(crate) fn modulo(self, other: Self) -> Option<Self> {
        let rem = self.rem(other)?;

        match rem.magnitude() != 0 && rem.negative != other.negative {
            true => rem.add(other),
            false => Some(rem),
        }
    }
}

impl Ord for Static {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.negative, other.negative) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => self.magnitude().cmp(&other.magnitude()),
            (true, true) => other.magnitude().cmp(&self.magnitude()),
        }
    }
}

impl PartialOrd for Static {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// A word of `width` bits, one to 64,
/// with every bit above the width clear.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Word {
    width: u8,
    bits: u64,
}

impl Word {
    pub(crate) fn new(width: u8, bits: u64) -> Self {
        Self {
            width,
            bits: bits & mask(width),
        }
    }

    /// Returns the word of `width` bits that holds
    /// a static integer, or `None` if it does not fit.
    pub(crate) fn from_static(width: u8, value: Static) -> Option<Self> {
        match value.unsigned() {
            Some(bits) if bits <= u128::from(mask(width)) => Some(Self::new(width, bits as u64)),
            _ => None,
        }
    }

    pub(crate) fn width(self) -> u8 {
        self.width
    }

    pub(crate) fn bits(self) -> u64 {
        self.bits
    }
}

/// The fields of the binary tower, by their degree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Tower {
    /// GF(2^8), hekate-math's `Block8`.
    B8,

    /// GF(2^16), hekate-math's `Block16`.
    B16,

    /// GF(2^32), hekate-math's `Block32`.
    B32,

    /// GF(2^64), hekate-math's `Block64`.
    B64,

    /// GF(2^128), hekate-math's `Block128`.
    B128,
}

impl Tower {
    pub fn bits(self) -> u32 {
        match self {
            Self::B8 => 8,
            Self::B16 => 16,
            Self::B32 => 32,
            Self::B64 => 64,
            Self::B128 => 128,
        }
    }

    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::B8 => "gf8",
            Self::B16 => "gf16",
            Self::B32 => "gf32",
            Self::B64 => "gf64",
            Self::B128 => "gf128",
        }
    }
}

/// An element of a tower field by its bits in the
/// flat basis, where the engine stores and multiplies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Field {
    tower: Tower,
    lo: u64,
    hi: u64,
}

impl Field {
    pub(crate) fn from_flat(tower: Tower, flat: u128) -> Self {
        let flat = match tower {
            Tower::B128 => flat,
            _ => flat & ((1u128 << tower.bits()) - 1),
        };

        Self {
            tower,
            lo: flat as u64,
            hi: (flat >> 64) as u64,
        }
    }

    pub(crate) fn from_coordinates(tower: Tower, coordinates: u128) -> Self {
        let flat = match tower {
            Tower::B8 => to_flat::<Block8>(coordinates),
            Tower::B16 => to_flat::<Block16>(coordinates),
            Tower::B32 => to_flat::<Block32>(coordinates),
            Tower::B64 => to_flat::<Block64>(coordinates),
            Tower::B128 => to_flat::<Block128>(coordinates),
        };

        Self::from_flat(tower, flat)
    }

    /// Returns the element whose tower coordinates are
    /// a static integer, or `None` if it does not fit.
    pub(crate) fn from_static(tower: Tower, value: Static) -> Option<Self> {
        match value.unsigned() {
            Some(bits @ (0 | 1)) => Some(Self::from_flat(tower, bits)),
            Some(bits) if tower == Tower::B128 || bits >> tower.bits() == 0 => {
                Some(Self::from_coordinates(tower, bits))
            }
            _ => None,
        }
    }

    pub(crate) fn tower(self) -> Tower {
        self.tower
    }

    pub(crate) fn flat(self) -> u128 {
        (u128::from(self.hi) << 64) | u128::from(self.lo)
    }

    pub(crate) fn coordinates(self) -> u128 {
        let flat = self.flat();

        match self.tower {
            Tower::B8 => to_tower::<Block8>(flat),
            Tower::B16 => to_tower::<Block16>(flat),
            Tower::B32 => to_tower::<Block32>(flat),
            Tower::B64 => to_tower::<Block64>(flat),
            Tower::B128 => to_tower::<Block128>(flat),
        }
    }

    pub(crate) fn coordinate(self, index: u32) -> Option<bool> {
        if index >= self.tower.bits() {
            return None;
        }

        let (flat, index) = (self.flat(), index as usize);

        Some(match self.tower {
            Tower::B8 => tower_bit::<Block8>(flat, index),
            Tower::B16 => tower_bit::<Block16>(flat, index),
            Tower::B32 => tower_bit::<Block32>(flat, index),
            Tower::B64 => tower_bit::<Block64>(flat, index),
            Tower::B128 => tower_bit::<Block128>(flat, index),
        })
    }

    pub(crate) fn is_zero(self) -> bool {
        self.flat() == 0
    }

    pub(crate) fn add(self, other: Self) -> Self {
        Self::from_flat(self.tower, self.flat() ^ other.flat())
    }

    pub(crate) fn mul(self, other: Self) -> Self {
        let (a, b) = (self.flat(), other.flat());

        let product = match self.tower {
            Tower::B8 => flat_mul::<Block8>(a, b),
            Tower::B16 => flat_mul::<Block16>(a, b),
            Tower::B32 => flat_mul::<Block32>(a, b),
            Tower::B64 => flat_mul::<Block64>(a, b),
            Tower::B128 => flat_mul::<Block128>(a, b),
        };

        Self::from_flat(self.tower, product)
    }

    pub(crate) fn invert(self) -> Self {
        let flat = self.flat();

        let inverse = match self.tower {
            Tower::B8 => flat_invert::<Block8>(flat),
            Tower::B16 => flat_invert::<Block16>(flat),
            Tower::B32 => flat_invert::<Block32>(flat),
            Tower::B64 => flat_invert::<Block64>(flat),
            Tower::B128 => flat_invert::<Block128>(flat),
        };

        Self::from_flat(self.tower, inverse)
    }

    pub(crate) fn promote(self, to: Tower) -> Option<Self> {
        let flat = self.flat();

        let promoted = match (self.tower, to) {
            (from, to) if from == to => flat,
            (Tower::B8, Tower::B16) => promote::<Block8, Block16>(flat),
            (Tower::B8, Tower::B32) => promote::<Block8, Block32>(flat),
            (Tower::B8, Tower::B64) => promote::<Block8, Block64>(flat),
            (Tower::B8, Tower::B128) => promote::<Block8, Block128>(flat),
            (Tower::B16, Tower::B32) => promote::<Block16, Block32>(flat),
            (Tower::B16, Tower::B64) => promote::<Block16, Block64>(flat),
            (Tower::B16, Tower::B128) => promote::<Block16, Block128>(flat),
            (Tower::B32, Tower::B64) => promote::<Block32, Block64>(flat),
            (Tower::B32, Tower::B128) => promote::<Block32, Block128>(flat),
            (Tower::B64, Tower::B128) => promote::<Block64, Block128>(flat),
            _ => return None,
        };

        Some(Self::from_flat(to, promoted))
    }
}

/// An element-wise operation on vectors of one field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Lanes {
    /// XOR: `+`, `-` and `xor`.
    Add,

    /// Flat multiplication: `*`.
    Mul,
}

/// Two operands of one numeric type, after a static
/// integer took the type of the sized operand it met.
#[derive(Clone, Copy)]
pub(crate) enum Pair {
    /// Two static integers.
    Ints(Static, Static),

    /// The bits of two words of one width.
    Words(u8, u64, u64),

    /// Two elements of one tower field.
    Fields(Field, Field),

    /// Two operands, one of them a term, by the kind they meet at.
    Terms(Kind),
}

impl Pair {
    pub(crate) fn kind(self) -> Kind {
        match self {
            Self::Ints(..) => Kind::Int,
            Self::Words(width, ..) => Kind::Word(width),
            Self::Fields(field, _) => Kind::Field(field.tower()),
            Self::Terms(kind) => kind,
        }
    }

    pub(crate) fn equal(self) -> Option<bool> {
        match self {
            Self::Ints(x, y) => Some(x == y),
            Self::Words(_, x, y) => Some(x == y),
            Self::Fields(x, y) => Some(x == y),
            Self::Terms(_) => None,
        }
    }
}

/// The kind of a number: a word of a width,
/// an element of a field, or an integer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// A word of this width.
    Word(u8),

    /// An element of this field.
    Field(Tower),

    /// An integer: a static one, or a term no width reached yet.
    Int,
}

impl Kind {
    pub(crate) fn of(ty: Scalar) -> Self {
        match ty {
            Scalar::Word(width) => Self::Word(width),
            Scalar::Field(tower) => Self::Field(tower),
            Scalar::Int(_) => Self::Int,
        }
    }

    pub(crate) fn tag(self) -> Tag {
        match self {
            Self::Word(width) => Tag::Word(width),
            Self::Field(tower) => Tag::Field(tower),
            Self::Int => Tag::Int,
        }
    }
}

/// What a condition says: a value known at
/// compile time, or a bit term that decides it.
pub(crate) enum Truth {
    /// A condition known at compile time, holding or not.
    Known(bool),

    /// The bit term that decides the condition row by row.
    Term(Term),
}

/// A symbol: its whole name, namespace included,
/// and the metadata the reader or a macro gave it.
#[derive(Clone, Debug)]
pub(crate) struct Symbol {
    pub(crate) name: Sym,
    pub(crate) meta: Option<Rc<Meta>>,
}

impl Symbol {
    pub(crate) fn plain(name: Sym) -> Self {
        Self { name, meta: None }
    }

    pub(crate) fn span(&self) -> Option<Span> {
        self.meta.as_ref().and_then(|meta| meta.span)
    }
}

/// The source span of a form and its metadata forms, in source order.
#[derive(Debug)]
pub(crate) struct Meta {
    pub(crate) span: Option<Span>,
    pub(crate) forms: Vec<Value>,
}

/// The text of a string, its bytes counted as live cells.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Text(Box<str>);

impl Text {
    pub(crate) fn new(text: &str) -> Rc<Self> {
        hold(text.len());

        Rc::new(Self(text.into()))
    }
}

impl Deref for Text {
    type Target = str;

    fn deref(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for Text {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl Drop for Text {
    fn drop(&mut self) {
        release(self.0.len());
    }
}

/// The items of a list or a vector.
#[derive(Clone, Debug)]
pub(crate) struct Seq(Rc<SeqData>);

impl Seq {
    pub(crate) fn new(items: Vec<Value>, meta: Option<Rc<Meta>>) -> Result<Self> {
        let depth = depth_over(items.iter())?;
        let terms = items.iter().any(Value::holds_term);

        hold(items.len());

        Ok(Self(Rc::new(SeqData {
            items,
            meta,
            depth,
            terms,
        })))
    }

    pub(crate) fn same(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    pub(crate) fn items(&self) -> &[Value] {
        &self.0.items
    }

    pub(crate) fn meta(&self) -> Option<&Rc<Meta>> {
        self.0.meta.as_ref()
    }

    pub(crate) fn span(&self) -> Option<Span> {
        self.0.meta.as_ref().and_then(|meta| meta.span)
    }
}

/// The entries of a map in insertion order, each key once.
#[derive(Clone, Debug)]
pub(crate) struct Map(Rc<MapData>);

impl Map {
    pub(crate) fn new(entries: Vec<(Value, Value)>, meta: Option<Rc<Meta>>) -> Result<Self> {
        if let Some((key, _)) = entries.iter().find(|(key, _)| key.holds_term()) {
            return Err(Fault::Key(Tag::of(key)).into());
        }

        let depth = depth_over(entries.iter().flat_map(|(key, value)| [key, value]))?;
        let terms = entries.iter().any(|(_, value)| value.holds_term());

        hold(entries.len() * 2);

        Ok(Self(Rc::new(MapData {
            entries,
            meta,
            depth,
            terms,
        })))
    }

    pub(crate) fn same(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    pub(crate) fn entries(&self) -> &[(Value, Value)] {
        &self.0.entries
    }

    pub(crate) fn meta(&self) -> Option<&Rc<Meta>> {
        self.0.meta.as_ref()
    }

    pub(crate) fn get(&self, key: &Value, meter: &mut Meter) -> Result<Option<&Value>> {
        for (candidate, value) in &self.0.entries {
            if key_eq(candidate, key, meter)? {
                return Ok(Some(value));
            }
        }

        Ok(None)
    }

    pub(crate) fn assoc(&self, key: Value, value: Value, meter: &mut Meter) -> Result<Self> {
        let mut entries = self.0.entries.clone();
        let mut found = None;

        for (index, (candidate, _)) in entries.iter().enumerate() {
            if key_eq(candidate, &key, meter)? {
                found = Some(index);
                break;
            }
        }

        match found {
            Some(index) => entries[index].1 = value,
            None => entries.push((key, value)),
        }

        Self::new(entries, self.0.meta.clone())
    }

    pub(crate) fn dissoc(&self, key: &Value, meter: &mut Meter) -> Result<Self> {
        let mut entries = Vec::with_capacity(self.0.entries.len());
        for (candidate, value) in &self.0.entries {
            if !key_eq(candidate, key, meter)? {
                entries.push((candidate.clone(), value.clone()));
            }
        }

        Self::new(entries, self.0.meta.clone())
    }
}

/// The members of a set in insertion order, each once.
#[derive(Clone, Debug)]
pub(crate) struct Set(Rc<SetData>);

impl Set {
    pub(crate) fn new(items: Vec<Value>, meta: Option<Rc<Meta>>) -> Result<Self> {
        if let Some(member) = items.iter().find(|member| member.holds_term()) {
            return Err(Fault::Key(Tag::of(member)).into());
        }

        let depth = depth_over(items.iter())?;

        hold(items.len());

        Ok(Self(Rc::new(SetData { items, meta, depth })))
    }

    pub(crate) fn same(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    pub(crate) fn items(&self) -> &[Value] {
        &self.0.items
    }

    pub(crate) fn meta(&self) -> Option<&Rc<Meta>> {
        self.0.meta.as_ref()
    }

    pub(crate) fn contains(&self, value: &Value, meter: &mut Meter) -> Result<bool> {
        for member in &self.0.items {
            if key_eq(member, value, meter)? {
                return Ok(true);
            }
        }

        Ok(false)
    }
}

/// What a function value runs.
pub(crate) enum Function {
    /// A `fn` with the values it captured.
    Closure(Closure),

    /// A function or a macro of the prelude.
    Builtin(&'static Builtin),

    /// `(partial f args...)`.
    Partial(Value, Seq, u16),

    /// `(comp fs...)`, applying the last function first.
    Comp(Seq, u16),

    /// `(constantly x)`.
    Constantly(Value),

    /// A `defcircuit` entry point, which runs and is never called.
    Circuit(Closure),
}

impl Function {
    pub(crate) fn captured(&self) -> &[Value] {
        match self {
            Self::Closure(closure) | Self::Circuit(closure) => &closure.captured,
            _ => &[],
        }
    }

    pub(crate) fn composed(&self) -> &[Value] {
        match self {
            Self::Comp(functions, _) => functions.items(),
            _ => &[],
        }
    }

    pub(crate) fn depth(&self) -> u16 {
        match self {
            Self::Closure(closure) | Self::Circuit(closure) => closure.depth,
            Self::Partial(_, _, depth) | Self::Comp(_, depth) => *depth,
            Self::Constantly(value) => value.depth().saturating_add(1),
            Self::Builtin(_) => 0,
        }
    }
}

impl fmt::Debug for Function {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Closure(_) => f.write_str("#<fn>"),
            Self::Builtin(builtin) => write!(f, "#<{}>", builtin.name),
            Self::Partial(..) => f.write_str("#<partial>"),
            Self::Comp(..) => f.write_str("#<comp>"),
            Self::Constantly(_) => f.write_str("#<constantly>"),
            Self::Circuit(_) => f.write_str("#<circuit>"),
        }
    }
}

/// A `fn` and the values it captured from its scope.
pub(crate) struct Closure {
    pub(crate) lambda: LambdaId,
    pub(crate) captured: Vec<Value>,
    pub(crate) depth: u16,
}

#[derive(Debug)]
struct SeqData {
    items: Vec<Value>,
    meta: Option<Rc<Meta>>,
    depth: u16,
    terms: bool,
}

impl Drop for SeqData {
    fn drop(&mut self) {
        release(self.items.len());
    }
}

#[derive(Debug)]
struct MapData {
    entries: Vec<(Value, Value)>,
    meta: Option<Rc<Meta>>,
    depth: u16,
    terms: bool,
}

impl Drop for MapData {
    fn drop(&mut self) {
        release(self.entries.len() * 2);
    }
}

#[derive(Debug)]
struct SetData {
    items: Vec<Value>,
    meta: Option<Rc<Meta>>,
    depth: u16,
}

impl Drop for SetData {
    fn drop(&mut self) {
        release(self.items.len());
    }
}

/// Compares two values as keys, the way `=` compares
/// them, with every refusal of `=` read as unequal.
pub(crate) fn key_eq(a: &Value, b: &Value, meter: &mut Meter) -> Result<bool> {
    meter.charge(1)?;

    let equal = match (&a.0, &b.0) {
        (Repr::Nil, Repr::Nil) => true,
        (
            Repr::Int(_) | Repr::Word(_) | Repr::Field(_),
            Repr::Int(_) | Repr::Word(_) | Repr::Field(_),
        ) => pair("=", a, b).is_ok_and(|pair| pair.equal() == Some(true)),
        (Repr::Str(x), Repr::Str(y)) => x == y,
        (Repr::Keyword(x), Repr::Keyword(y)) => x == y,
        (Repr::Symbol(x), Repr::Symbol(y)) => x.name == y.name,
        (Repr::List(x) | Repr::Vector(x), Repr::List(y) | Repr::Vector(y)) => {
            x.same(y) || keys_eq(x.items(), y.items(), meter)?
        }
        (Repr::Map(x), Repr::Map(y)) => x.same(y) || maps_eq(x, y, meter)?,
        (Repr::Set(x), Repr::Set(y)) => x.same(y) || sets_eq(x, y, meter)?,
        (Repr::Fn(x), Repr::Fn(y)) => Rc::ptr_eq(x, y),
        (Repr::Type(x), Repr::Type(y)) => x == y,
        (Repr::Record(x), Repr::Record(y)) => {
            Rc::ptr_eq(x, y)
                || (Rc::ptr_eq(x.ty(), y.ty()) && keys_eq(x.fields(), y.fields(), meter)?)
        }
        (Repr::Term(_), _) => return Err(Fault::Key(Tag::of(a)).into()),
        (_, Repr::Term(_)) => return Err(Fault::Key(Tag::of(b)).into()),
        _ => false,
    };

    Ok(equal)
}

/// Compares two runs of values item by item as keys.
pub(crate) fn keys_eq(xs: &[Value], ys: &[Value], meter: &mut Meter) -> Result<bool> {
    if xs.len() != ys.len() {
        return Ok(false);
    }

    for (x, y) in xs.iter().zip(ys) {
        if !key_eq(x, y, meter)? {
            return Ok(false);
        }
    }

    Ok(true)
}

/// Tells whether each entry of `x` has an entry in
/// `y` at its key, holding a value `eq` finds equal.
pub(crate) fn map_within(
    x: &Map,
    y: &Map,
    meter: &mut Meter,
    eq: fn(&Value, &Value, &mut Meter) -> Result<bool>,
) -> Result<bool> {
    for (key, value) in x.entries() {
        match y.get(key, meter)? {
            Some(other) if eq(value, other, meter)? => {}
            _ => return Ok(false),
        }
    }

    Ok(true)
}

/// Pairs the operands of `op` as one numeric type, or refuses them as `op` does.
pub(crate) fn pair(op: &'static str, a: &Value, b: &Value) -> Result<Pair> {
    let kind = meet(op, a, b)?;

    if a.term().is_some() || b.term().is_some() {
        fits(op, a, kind)?;
        fits(op, b, kind)?;

        return Ok(Pair::Terms(kind));
    }

    match kind {
        Kind::Int => Ok(Pair::Ints(int_of(op, a)?, int_of(op, b)?)),
        Kind::Word(width) => Ok(Pair::Words(
            width,
            bits_of(op, a, width)?,
            bits_of(op, b, width)?,
        )),
        Kind::Field(tower) => Ok(Pair::Fields(
            element_of(op, a, tower)?,
            element_of(op, b, tower)?,
        )),
    }
}

/// Returns the depth of a value holding `values`,
/// refusing one deeper than the reader accepts.
pub(crate) fn depth_over<'a>(values: impl Iterator<Item = &'a Value>) -> Result<u16> {
    let deepest = values.map(Value::depth).max().unwrap_or(0);

    match deepest < MAX_DEPTH {
        true => Ok(deepest + 1),
        false => Err(Fault::TooDeep.into()),
    }
}

/// Applies `op` to elements of `tower` lane by lane up to
/// the shorter input, as many lanes per packed value as fit.
pub(crate) fn combine(tower: Tower, op: Lanes, a: &[Field], b: &[Field]) -> Vec<Field> {
    match tower {
        Tower::B8 => combine_in::<Block8>(tower, op, a, b),
        Tower::B16 => combine_in::<Block16>(tower, op, a, b),
        Tower::B32 => combine_in::<Block32>(tower, op, a, b),
        Tower::B64 => combine_in::<Block64>(tower, op, a, b),
        Tower::B128 => combine_in::<Block128>(tower, op, a, b),
    }
}

/// Inverts elements of `tower` with one field inversion
/// (Montgomery's trick), or returns `None` if one is zero.
pub(crate) fn invert_all(tower: Tower, values: &[Field]) -> Option<Vec<Field>> {
    match tower {
        Tower::B8 => invert_in::<Block8>(tower, values),
        Tower::B16 => invert_in::<Block16>(tower, values),
        Tower::B32 => invert_in::<Block32>(tower, values),
        Tower::B64 => invert_in::<Block64>(tower, values),
        Tower::B128 => invert_in::<Block128>(tower, values),
    }
}

/// Returns the cells alive on this thread.
pub(crate) fn live_cells() -> u64 {
    LIVE.with(Cell::get)
}

/// Counts `cells` alive until a matching `release`.
pub(crate) fn hold(cells: usize) {
    LIVE.with(|live| live.set(live.get().saturating_add(cells as u64)));
}

/// Ends the life of `cells` that `hold` counted.
pub(crate) fn release(cells: usize) {
    LIVE.with(|live| live.set(live.get().saturating_sub(cells as u64)));
}

fn mask(width: u8) -> u64 {
    match width {
        64.. => u64::MAX,
        _ => (1u64 << width) - 1,
    }
}

fn to_flat<F: Raw>(coordinates: u128) -> u128 {
    F::from(coordinates).to_hardware().into_raw().raw()
}

fn to_tower<F: Raw>(flat: u128) -> u128 {
    Flat::from_raw(F::from(flat)).to_tower().raw()
}

fn tower_bit<F: Raw>(flat: u128, index: usize) -> bool {
    Flat::from_raw(F::from(flat)).tower_bit(index) == 1
}

fn flat_mul<F: Raw>(a: u128, b: u128) -> u128 {
    (Flat::from_raw(F::from(a)) * Flat::from_raw(F::from(b)))
        .into_raw()
        .raw()
}

fn flat_invert<F: Raw>(flat: u128) -> u128 {
    Flat::from_raw(F::from(flat))
        .to_tower()
        .invert()
        .to_hardware()
        .into_raw()
        .raw()
}

fn promote<F: Raw, T: Raw + FlatPromote<F>>(flat: u128) -> u128 {
    T::promote_flat(Flat::from_raw(F::from(flat)))
        .into_raw()
        .raw()
}

fn combine_in<F: Raw>(tower: Tower, op: Lanes, a: &[Field], b: &[Field]) -> Vec<Field> {
    let width = <Flat<F> as PackableField>::WIDTH;
    let len = a.len().min(b.len());
    let packed = len - len % width;

    let mut out = Vec::with_capacity(len);
    let mut left = vec![Flat::<F>::default(); width];
    let mut right = vec![Flat::<F>::default(); width];

    for start in (0..packed).step_by(width) {
        for lane in 0..width {
            left[lane] = lift::<F>(a[start + lane]);
            right[lane] = lift::<F>(b[start + lane]);
        }

        let x = <Flat<F> as PackableField>::pack(&left);
        let y = <Flat<F> as PackableField>::pack(&right);

        let z = match op {
            Lanes::Add => x + y,
            Lanes::Mul => x * y,
        };

        <Flat<F> as PackableField>::unpack(z, &mut left);

        out.extend(
            left.iter()
                .map(|lane| Field::from_flat(tower, lane.into_raw().raw())),
        );
    }

    for index in packed..len {
        let (x, y) = (a[index], b[index]);
        out.push(match op {
            Lanes::Add => x.add(y),
            Lanes::Mul => x.mul(y),
        });
    }

    out
}

fn invert_in<F: Raw>(tower: Tower, values: &[Field]) -> Option<Vec<Field>> {
    if values.iter().any(|value| value.is_zero()) {
        return None;
    }

    let Some((&first, rest)) = values.split_first() else {
        return Some(Vec::new());
    };

    let mut prefix = Vec::with_capacity(values.len());
    let mut running = lift::<F>(first);

    prefix.push(running);

    for &value in rest {
        running *= lift::<F>(value);
        prefix.push(running);
    }

    let mut inverse = running.to_tower().invert().to_hardware();
    let mut out = vec![Field::from_flat(tower, 0); values.len()];

    for index in (1..values.len()).rev() {
        let element = inverse * prefix[index - 1];

        out[index] = Field::from_flat(tower, element.into_raw().raw());
        inverse *= lift::<F>(values[index]);
    }

    out[0] = Field::from_flat(tower, inverse.into_raw().raw());

    Some(out)
}

fn lift<F: Raw>(field: Field) -> Flat<F> {
    Flat::from_raw(F::from(field.flat()))
}

fn maps_eq(x: &Map, y: &Map, meter: &mut Meter) -> Result<bool> {
    if x.entries().len() != y.entries().len() {
        return Ok(false);
    }

    Ok(map_within(x, y, meter, key_eq)? && map_within(y, x, meter, key_eq)?)
}

fn sets_eq(x: &Set, y: &Set, meter: &mut Meter) -> Result<bool> {
    if x.items().len() != y.items().len() {
        return Ok(false);
    }

    Ok(set_within(x, y, meter)? && set_within(y, x, meter)?)
}

fn set_within(x: &Set, y: &Set, meter: &mut Meter) -> Result<bool> {
    for item in x.items() {
        if !y.contains(item, meter)? {
            return Ok(false);
        }
    }

    Ok(true)
}

fn meet(op: &'static str, a: &Value, b: &Value) -> Result<Kind> {
    let x = a.kind().ok_or_else(|| numbers(op, a))?;
    let y = b.kind().ok_or_else(|| numbers(op, b))?;

    match (x, y) {
        (Kind::Int, Kind::Int) => Ok(x),
        (Kind::Word(p), Kind::Word(q)) if p == q => Ok(x),
        (Kind::Field(p), Kind::Field(q)) if p == q => Ok(x),
        (Kind::Int, Kind::Word(_) | Kind::Field(_)) | (Kind::Word(1), Kind::Field(_)) => Ok(y),
        (Kind::Word(_) | Kind::Field(_), Kind::Int) | (Kind::Field(_), Kind::Word(1)) => Ok(x),
        _ => Err(Fault::Mismatch {
            expected: Tag::of(a),
            got: Tag::of(b),
        }
        .into()),
    }
}

fn fits(op: &'static str, value: &Value, kind: Kind) -> Result<()> {
    match (&value.0, kind) {
        (Repr::Int(_), Kind::Word(width)) => bits_of(op, value, width).map(drop),
        (Repr::Int(_), Kind::Field(tower)) => element_of(op, value, tower).map(drop),
        _ => Ok(()),
    }
}

fn int_of(op: &'static str, value: &Value) -> Result<Static> {
    match &value.0 {
        Repr::Int(int) => Ok(*int),
        _ => Err(numbers(op, value)),
    }
}

fn bits_of(op: &'static str, value: &Value, width: u8) -> Result<u64> {
    match &value.0 {
        Repr::Word(word) => Ok(word.bits()),
        Repr::Int(int) => match Word::from_static(width, *int) {
            Some(word) => Ok(word.bits()),
            None => Err(Fault::DoesNotFit {
                value: *int,
                into: Tag::Word(width),
            }
            .into()),
        },
        _ => Err(numbers(op, value)),
    }
}

fn element_of(op: &'static str, value: &Value, tower: Tower) -> Result<Field> {
    match &value.0 {
        Repr::Field(field) => Ok(*field),
        Repr::Word(bit) => Ok(Field::from_flat(tower, u128::from(bit.bits()))),
        Repr::Int(int) => match Field::from_static(tower, *int) {
            Some(field) => Ok(field),
            None => Err(Fault::DoesNotFit {
                value: *int,
                into: Tag::Field(tower),
            }
            .into()),
        },
        _ => Err(numbers(op, value)),
    }
}

fn numbers(op: &'static str, got: &Value) -> super::fault::Error {
    Fault::Argument {
        op,
        expected: "numbers",
        got: Tag::of(got),
    }
    .into()
}
