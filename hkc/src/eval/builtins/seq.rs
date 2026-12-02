// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use core::cmp::Ordering;
use std::borrow::Cow;
use std::rc::Rc;

use heka_rt::field::Tower;

use crate::eval::Interpreter;
use crate::eval::check;
use crate::eval::fault::{Fault, Result};
use crate::eval::types::{Record, Type, cast, coerce};
use crate::eval::value::{
    Field, Function, Kind, Lanes, Map, Meta, Repr, Seq, Set, Static, Value, Word, combine,
    depth_over, invert_all, key_eq,
};
use crate::source::Span;
use crate::syntax::forest::MAX_DEPTH;

use super::{Builtin, Driver, Source, Step, argument, index, list, lookup, seq_items, vector};

pub(super) static BUILTINS: &[Builtin] = &[
    Builtin::pure("seq", 1, Some(1), seq),
    Builtin::pure("first", 1, Some(1), first),
    Builtin::pure("second", 1, Some(1), second),
    Builtin::pure("rest", 1, Some(1), rest),
    Builtin::pure("next", 1, Some(1), next),
    Builtin::pure("last", 1, Some(1), last),
    Builtin::pure("butlast", 1, Some(1), butlast),
    Builtin::pure("nth", 2, Some(3), nth),
    Builtin::pure("count", 1, Some(1), count),
    Builtin::pure("empty?", 1, Some(1), empty),
    Builtin::pure("cons", 2, Some(2), cons),
    Builtin::pure("conj", 0, None, conj),
    Builtin::pure("concat", 0, None, concat),
    Builtin::pure("list", 0, None, list_of),
    Builtin::pure("vector", 0, None, vector_of),
    Builtin::pure("vec", 1, Some(1), vec),
    Builtin::pure("into", 2, Some(2), into),
    Builtin::calls("map", 2, None, map),
    Builtin::calls("mapv", 2, None, mapv),
    Builtin::calls("map-indexed", 2, Some(2), map_indexed),
    Builtin::calls("mapcat", 2, None, mapcat),
    Builtin::calls("filter", 2, Some(2), filter),
    Builtin::calls("filterv", 2, Some(2), filterv),
    Builtin::calls("remove", 2, Some(2), remove),
    Builtin::calls("reduce", 2, Some(3), reduce),
    Builtin::pure("range", 0, Some(3), range),
    Builtin::pure("repeat", 1, Some(2), repeat),
    Builtin::pure("take", 2, Some(2), take),
    Builtin::pure("drop", 2, Some(2), drop),
    Builtin::calls("take-while", 2, Some(2), take_while),
    Builtin::calls("drop-while", 2, Some(2), drop_while),
    Builtin::pure("reverse", 1, Some(1), reverse),
    Builtin::pure("partition", 2, Some(4), partition),
    Builtin::pure("interleave", 0, None, interleave),
    Builtin::pure("zipmap", 2, Some(2), zipmap),
    Builtin::calls("apply", 2, None, apply),
    Builtin::calls("every?", 2, Some(2), every),
    Builtin::calls("some", 2, Some(2), some),
    Builtin::pure("identity", 1, Some(1), identity),
    Builtin::pure("comp", 0, None, comp),
    Builtin::pure("partial", 1, None, partial),
    Builtin::pure("constantly", 1, Some(1), constantly),
    Builtin::pure("get", 2, Some(3), get),
    Builtin::pure("get-in", 2, Some(3), get_in),
    Builtin::pure("assoc", 3, None, assoc),
    Builtin::pure("assoc-in", 3, Some(3), assoc_in),
    Builtin::calls("update", 3, None, update),
    Builtin::calls("update-in", 3, None, update_in),
    Builtin::pure("dissoc", 1, None, dissoc),
    Builtin::pure("keys", 1, Some(1), keys),
    Builtin::pure("vals", 1, Some(1), vals),
    Builtin::pure("merge", 0, None, merge),
    Builtin::pure("contains?", 2, Some(2), contains),
    Builtin::pure("hash-map", 0, None, hash_map),
    Builtin::pure("hash-set", 0, None, hash_set),
    Builtin::pure("set", 1, Some(1), set),
];

#[derive(Clone, Copy)]
enum Finish {
    List,
    Vector,
    Concat,
}

impl Finish {
    fn done(self, interp: &mut Interpreter, items: Vec<Value>) -> Result<Step> {
        let value = match self {
            Self::List => list(interp, items)?,
            Self::Vector => vector(interp, items)?,
            Self::Concat => {
                let mut out = Vec::new();
                for part in &items {
                    let part = seq_items("mapcat", part)?;
                    interp.check_items(out.len() + part.len())?;
                    out.extend(part.iter().cloned());
                }

                list(interp, out)?
            }
        };

        Ok(Step::Done(value))
    }
}

/// A `map`, `mapv`, `mapcat` or `map-indexed` between the calls of its function.
pub(crate) struct Mapping {
    f: Value,
    colls: Vec<Source>,
    len: usize,
    indexed: bool,
    out: Vec<Value>,
    finish: Finish,
}

impl Mapping {
    pub(super) fn resume(mut self, interp: &mut Interpreter, value: Value) -> Result<Step> {
        self.out.push(value);
        self.next(interp)
    }

    fn begin(
        interp: &mut Interpreter,
        op: &'static str,
        args: &[Value],
        indexed: bool,
        finish: Finish,
    ) -> Result<Step> {
        let (f, colls) = (&args[0], &args[1..]);

        if !indexed && let Some(items) = lanes(f, colls)? {
            return finish.done(interp, items);
        }

        let colls = colls
            .iter()
            .map(|coll| Source::of(op, coll))
            .collect::<Result<Vec<_>>>()?;

        let len = colls.iter().map(Source::len).min().unwrap_or(0);

        let mapping = Self {
            f: f.clone(),
            colls,
            len,
            indexed,
            out: Vec::with_capacity(len),
            finish,
        };

        mapping.next(interp)
    }

    fn next(self, interp: &mut Interpreter) -> Result<Step> {
        let at = self.out.len();

        if at == self.len {
            return self.finish.done(interp, self.out);
        }

        if self.indexed {
            interp.stack.push(Value::count(at));
        }

        for coll in &self.colls {
            interp.stack.push(coll.get(at)?);
        }

        let argc = self.colls.len() + usize::from(self.indexed);

        Ok(Step::Call(self.f.clone(), argc, Driver::Map(self)))
    }
}

/// A `filter`, `filterv` or `remove` between the calls of its predicate.
pub(crate) struct Filtering {
    f: Value,
    items: Source,
    at: usize,
    keep: bool,
    out: Vec<Value>,
    finish: Finish,
}

impl Filtering {
    pub(super) fn resume(mut self, interp: &mut Interpreter, value: Value) -> Result<Step> {
        if value.truth()? == self.keep {
            self.out.push(self.items.get(self.at)?);
        }

        self.at += 1;

        self.next(interp)
    }

    fn begin(
        interp: &mut Interpreter,
        op: &'static str,
        args: &[Value],
        keep: bool,
        finish: Finish,
    ) -> Result<Step> {
        let items = Source::of(op, &args[1])?;
        let filtering = Self {
            f: args[0].clone(),
            items,
            at: 0,
            keep,
            out: Vec::new(),
            finish,
        };

        filtering.next(interp)
    }

    fn next(self, interp: &mut Interpreter) -> Result<Step> {
        if self.at == self.items.len() {
            return self.finish.done(interp, self.out);
        }

        interp.stack.push(self.items.get(self.at)?);

        Ok(Step::Call(self.f.clone(), 1, Driver::Filter(self)))
    }
}

/// A `reduce` between the calls of its function.
pub(crate) struct Reducing {
    f: Value,
    items: Source,
    at: usize,
}

impl Reducing {
    pub(super) fn resume(self, interp: &mut Interpreter, value: Value) -> Result<Step> {
        self.next(interp, value)
    }

    fn next(mut self, interp: &mut Interpreter, acc: Value) -> Result<Step> {
        if self.at == self.items.len() {
            return Ok(Step::Done(acc));
        }

        let item = self.items.get(self.at)?;

        self.at += 1;

        interp.stack.push(acc);
        interp.stack.push(item);

        Ok(Step::Call(self.f.clone(), 2, Driver::Reduce(self)))
    }
}

#[derive(Clone, Copy)]
enum Scan {
    TakeWhile,
    DropWhile,
    Every,
    Find,
}

/// A `take-while`, `drop-while`, `every?`
/// or `some` between the calls of its predicate.
pub(crate) struct Scanning {
    f: Value,
    items: Source,
    at: usize,
    scan: Scan,
}

impl Scanning {
    pub(super) fn resume(mut self, interp: &mut Interpreter, value: Value) -> Result<Step> {
        let done = match (self.scan, value.truth()?) {
            (Scan::TakeWhile, false) => {
                let taken = self.items.take(0, self.at)?;

                Some(list(interp, taken)?)
            }
            (Scan::DropWhile, false) => {
                let rest = self.items.take(self.at, self.items.len())?;

                Some(list(interp, rest)?)
            }
            (Scan::Every, false) => Some(Value::bit(false)),
            (Scan::Find, true) => Some(value),
            _ => None,
        };

        match done {
            Some(value) => Ok(Step::Done(value)),
            None => {
                self.at += 1;
                self.next(interp)
            }
        }
    }

    fn begin(
        interp: &mut Interpreter,
        op: &'static str,
        args: &[Value],
        scan: Scan,
    ) -> Result<Step> {
        let items = Source::of(op, &args[1])?;
        let scanning = Self {
            f: args[0].clone(),
            items,
            at: 0,
            scan,
        };

        scanning.next(interp)
    }

    fn next(self, interp: &mut Interpreter) -> Result<Step> {
        if self.at == self.items.len() {
            let value = match self.scan {
                Scan::TakeWhile => {
                    let taken = self.items.take(0, self.at)?;

                    list(interp, taken)?
                }
                Scan::DropWhile => list(interp, Vec::new())?,
                Scan::Every => Value::bit(true),
                Scan::Find => Value::NIL,
            };

            return Ok(Step::Done(value));
        }

        interp.stack.push(self.items.get(self.at)?);

        Ok(Step::Call(self.f.clone(), 1, Driver::Scan(self)))
    }
}

/// An `update` or `update-in` while its function runs:
/// the keys of the path and the collections along it.
pub(crate) struct Updating {
    path: Vec<Value>,
    colls: Vec<Value>,
}

impl Updating {
    pub(super) fn resume(self, interp: &mut Interpreter, value: Value) -> Result<Step> {
        rebuild(interp, &self.colls, &self.path, value).map(Step::Done)
    }

    fn begin(
        interp: &mut Interpreter,
        op: &'static str,
        coll: &Value,
        path: Vec<Value>,
        f: &Value,
        extra: &[Value],
    ) -> Result<Step> {
        let colls = descend(interp, op, coll, &path)?;

        let old = match (colls.last(), path.last()) {
            (Some(inner), Some(key)) => lookup(interp, op, inner, key)?.unwrap_or(Value::NIL),
            _ => Value::NIL,
        };

        interp.stack.push(old);
        interp.stack.extend(extra.iter().cloned());

        let argc = 1 + extra.len();

        Ok(Step::Call(
            f.clone(),
            argc,
            Driver::Update(Self { path, colls }),
        ))
    }
}

fn seq(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let items = seq_items("seq", &args[0])?;

    match (&args[0].0, items.is_empty()) {
        (_, true) => Ok(Value::NIL),
        (Repr::List(_), false) => Ok(args[0].clone()),
        (_, false) => list(interp, items.into_owned()),
    }
}

fn first(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    item_or_nil("first", &args[0], 0)
}

fn second(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    item_or_nil("second", &args[0], 1)
}

fn rest(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let items = seq_items("rest", &args[0])?;

    list(interp, items.get(1..).unwrap_or_default().to_vec())
}

fn next(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let items = seq_items("next", &args[0])?;

    match items.get(1..) {
        Some(tail) if !tail.is_empty() => list(interp, tail.to_vec()),
        _ => Ok(Value::NIL),
    }
}

fn last(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let items = Source::of("last", &args[0])?;

    match items.len() {
        0 => Ok(Value::NIL),
        len => items.get(len - 1),
    }
}

fn butlast(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let items = seq_items("butlast", &args[0])?;

    match items.split_last() {
        Some((_, init)) if !init.is_empty() => list(interp, init.to_vec()),
        _ => Ok(Value::NIL),
    }
}

fn nth(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    if let (Some(_), Repr::List(_) | Repr::Vector(_), None) =
        (args[1].term(), &args[0].0, args.get(2))
    {
        return check::ops::stream(interp, "nth", &args[0], &args[1], span);
    }

    check::needs(interp, "nth", "index", &args[1])?;

    let at = index("nth", &args[1])?;

    let items = match &args[0].0 {
        Repr::Nil => &[][..],
        Repr::List(seq) | Repr::Vector(seq) => seq.items(),
        _ => return Err(argument("nth", "list or vector", &args[0])),
    };

    match (items.get(at), args.get(2)) {
        (Some(item), _) => Ok(item.clone()),
        (None, Some(default)) => Ok(default.clone()),
        (None, None) if args[0].is_nil() => Ok(Value::NIL),
        (None, None) => Err(Fault::Index {
            index: at as u64,
            count: items.len() as u64,
        }
        .into()),
    }
}

fn count(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    if let Repr::Str(text) = &args[0].0 {
        interp.charge(text.len() as u64)?;
    }

    Ok(Value::count(length("count", &args[0])?))
}

fn empty(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let empty = match &args[0].0 {
        Repr::Str(text) => text.is_empty(),
        _ => length("empty?", &args[0])? == 0,
    };

    Ok(Value::bit(empty))
}

fn cons(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let tail = seq_items("cons", &args[1])?;

    let mut items = Vec::with_capacity(tail.len() + 1);
    items.push(args[0].clone());
    items.extend(tail.iter().cloned());

    list(interp, items)
}

fn conj(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    match args.split_first() {
        Some((coll, items)) => conj_all(interp, "conj", coll, items),
        None => vector(interp, Vec::new()),
    }
}

fn concat(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    let words = args
        .iter()
        .map(|arg| match arg.0 {
            Repr::Word(word) => Some(word),
            _ => None,
        })
        .collect::<Option<Vec<_>>>();

    if let Some(words) = words.filter(|words| !words.is_empty()) {
        return join(&words);
    }

    let width = args.iter().try_fold(0u32, |total, arg| {
        let kind = match &arg.0 {
            Repr::Term(_) => check::resolved(interp, arg.clone()).kind(),
            _ => arg.kind(),
        };

        match kind {
            Some(Kind::Word(width)) => Some(total + u32::from(width)),
            _ => None,
        }
    });

    if let Some(width) = width
        && !args.is_empty()
    {
        let width = u8::try_from(width)
            .ok()
            .filter(|width| *width <= 64)
            .ok_or(Fault::WordWidth)?;

        let ty = Value(Repr::Type(Type::Uint(width)));
        let resolved = args
            .iter()
            .map(|arg| check::resolved(interp, arg.clone()))
            .collect();

        return cast(interp, &ty, Value::vector(resolved)?, span);
    }

    let mut items = Vec::new();
    for arg in args {
        let part = seq_items("concat", arg)?;
        interp.check_items(items.len() + part.len())?;
        items.extend(part.iter().cloned());
    }

    list(interp, items)
}

fn list_of(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    list(interp, args.to_vec())
}

fn vector_of(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    vector(interp, args.to_vec())
}

fn vec(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    match &args[0].0 {
        Repr::Vector(_) => Ok(args[0].clone()),
        _ => {
            let items = seq_items("vec", &args[0])?.into_owned();

            vector(interp, items)
        }
    }
}

fn into(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let items = seq_items("into", &args[1])?;

    conj_all(interp, "into", &args[0], &items)
}

fn map(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    Mapping::begin(interp, "map", args, false, Finish::List)
}

fn mapv(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    Mapping::begin(interp, "mapv", args, false, Finish::Vector)
}

fn map_indexed(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    Mapping::begin(interp, "map-indexed", args, true, Finish::List)
}

fn mapcat(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    Mapping::begin(interp, "mapcat", args, false, Finish::Concat)
}

fn filter(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    Filtering::begin(interp, "filter", args, true, Finish::List)
}

fn filterv(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    Filtering::begin(interp, "filterv", args, true, Finish::Vector)
}

fn remove(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    Filtering::begin(interp, "remove", args, false, Finish::List)
}

fn reduce(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    let items = Source::of("reduce", &args[args.len() - 1])?;
    let f = args[0].clone();

    match (args.len(), items.len()) {
        (3, _) => Reducing { f, items, at: 0 }.next(interp, args[1].clone()),
        (_, 0) => Ok(Step::Tail(f, 0)),
        _ => {
            let first = items.get(0)?;

            Reducing { f, items, at: 1 }.next(interp, first)
        }
    }
}

fn range(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let unit = Static::new(false, 1);

    let (start, end, step) = match args {
        [end] => (Static::ZERO, int("range", end)?, unit),
        [start, end] => (int("range", start)?, int("range", end)?, unit),
        [start, end, step] => (
            int("range", start)?,
            int("range", end)?,
            int("range", step)?,
        ),
        _ => return Err(Fault::Unbounded("range").into()),
    };

    let count = match step.cmp(&Static::ZERO) {
        Ordering::Greater if end > start => distance(end, start, step),
        Ordering::Less if start > end => distance(start, end, step.neg()),
        Ordering::Equal if start != end => return Err(Fault::Unbounded("range").into()),
        _ => 0,
    };

    interp.check_items(count)?;

    let mut items = Vec::with_capacity(count);
    let mut at = start;

    for position in 0..count {
        if position > 0 {
            at = at.add(step).ok_or(Fault::Overflow("range"))?;
        }

        items.push(Value::int(at));
    }

    list(interp, items)
}

fn repeat(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let [count, value] = args else {
        return Err(Fault::Unbounded("repeat").into());
    };

    let count = amount("repeat", count)?;

    interp.check_items(count)?;

    list(interp, vec![value.clone(); count])
}

fn take(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let count = amount("take", &args[0])?;
    let items = seq_items("take", &args[1])?;

    list(interp, items[..count.min(items.len())].to_vec())
}

fn drop(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let count = amount("drop", &args[0])?;
    let items = seq_items("drop", &args[1])?;

    list(interp, items[count.min(items.len())..].to_vec())
}

fn take_while(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    Scanning::begin(interp, "take-while", args, Scan::TakeWhile)
}

fn drop_while(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    Scanning::begin(interp, "drop-while", args, Scan::DropWhile)
}

fn reverse(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let mut items = seq_items("reverse", &args[0])?.into_owned();
    items.reverse();

    list(interp, items)
}

fn partition(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let size = amount("partition", &args[0])?;

    let step = match args.len() {
        2 => size,
        _ => amount("partition", &args[1])?,
    };

    if size == 0 || step == 0 {
        return Err(Fault::Unbounded("partition").into());
    }

    let items = seq_items("partition", &args[args.len() - 1])?;

    let pad = match args.len() {
        4 => Some(seq_items("partition", &args[2])?),
        _ => None,
    };

    let mut chunks = Vec::new();
    let mut start = 0;

    while start < items.len() {
        let end = start.saturating_add(size);

        match (items.get(start..end), &pad) {
            (Some(chunk), _) => chunks.push(list(interp, chunk.to_vec())?),
            (None, Some(pad)) => {
                let mut chunk = items[start..].to_vec();
                chunk.extend(pad.iter().take(end - items.len()).cloned());
                chunks.push(list(interp, chunk)?);

                break;
            }
            (None, None) => break,
        }

        start = start.saturating_add(step);
    }

    list(interp, chunks)
}

fn interleave(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let colls = args
        .iter()
        .map(|coll| seq_items("interleave", coll))
        .collect::<Result<Vec<_>>>()?;

    let len = colls.iter().map(|items| items.len()).min().unwrap_or(0);

    interp.check_items(len.saturating_mul(colls.len()))?;

    let mut items = Vec::with_capacity(len * colls.len());
    for at in 0..len {
        items.extend(colls.iter().map(|coll| coll[at].clone()));
    }

    list(interp, items)
}

fn zipmap(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let keys = seq_items("zipmap", &args[0])?;
    let vals = seq_items("zipmap", &args[1])?;

    let mut entries = Vec::with_capacity(keys.len().min(vals.len()));
    for (key, value) in keys.iter().zip(vals.iter()) {
        put(interp, &mut entries, key.clone(), value.clone())?;
    }

    map_of(interp, entries, None)
}

fn apply(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    let last = args.len() - 1;
    let spread = Source::of("apply", &args[last])?;
    let count = spread.len();

    interp.charge(count as u64)?;
    interp.stack.extend(args[1..last].iter().cloned());

    for at in 0..count {
        let item = spread.get(at)?;
        interp.stack.push(item);
    }

    Ok(Step::Tail(args[0].clone(), last - 1 + count))
}

fn every(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    Scanning::begin(interp, "every?", args, Scan::Every)
}

fn some(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    Scanning::begin(interp, "some", args, Scan::Find)
}

fn identity(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    Ok(args[0].clone())
}

fn comp(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    match args {
        [f] => Ok(f.clone()),
        _ => {
            let depth = depth_over(args.iter())?;

            interp.allocate(args.len())?;

            let functions = Seq::new(args.to_vec(), None)?;

            Ok(Value::func(Function::Comp(functions, depth)))
        }
    }
}

fn partial(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    match args {
        [f] => Ok(f.clone()),
        _ => {
            let depth = depth_over(args.iter())?;

            interp.allocate(args.len() - 1)?;

            let bound = Seq::new(args[1..].to_vec(), None)?;

            Ok(Value::func(Function::Partial(
                args[0].clone(),
                bound,
                depth,
            )))
        }
    }
}

fn constantly(_: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    depth_over(args.iter())?;

    Ok(Value::func(Function::Constantly(args[0].clone())))
}

fn get(interp: &mut Interpreter, args: &[Value], span: Span) -> Result<Value> {
    if let (Some(_), Repr::Vector(_), None) = (args[1].term(), &args[0].0, args.get(2)) {
        return check::ops::stream(interp, "get", &args[0], &args[1], span);
    }

    let found = lookup(interp, "get", &args[0], &args[1])?;

    Ok(found.or_else(|| args.get(2).cloned()).unwrap_or(Value::NIL))
}

fn get_in(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let path = seq_items("get-in", &args[1])?;

    let mut at = args[0].clone();
    for key in path.iter() {
        match lookup(interp, "get-in", &at, key)? {
            Some(next) => at = next,
            None => return Ok(args.get(2).cloned().unwrap_or(Value::NIL)),
        }
    }

    Ok(at)
}

fn assoc(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let pairs = paired("assoc", &args[1..])?;

    let mut out = args[0].clone();
    for pair in pairs.chunks(2) {
        out = assoc_one(interp, &out, &pair[0], &pair[1])?;
    }

    Ok(out)
}

fn assoc_in(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let path = key_path("assoc-in", &args[1])?;
    let colls = descend(interp, "assoc-in", &args[0], &path)?;

    rebuild(interp, &colls, &path, args[2].clone())
}

fn update(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    let path = vec![args[1].clone()];

    Updating::begin(interp, "update", &args[0], path, &args[2], &args[3..])
}

fn update_in(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Step> {
    let path = key_path("update-in", &args[1])?.into_owned();

    Updating::begin(interp, "update-in", &args[0], path, &args[2], &args[3..])
}

fn dissoc(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    match &args[0].0 {
        Repr::Nil => Ok(Value::NIL),
        Repr::Map(map) => {
            let mut map = map.clone();
            for key in &args[1..] {
                map = map.dissoc(key, &mut interp.meter)?;
            }

            Ok(Value(Repr::Map(map)))
        }
        _ => Err(argument("dissoc", "map", &args[0])),
    }
}

fn keys(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let keys = match &args[0].0 {
        Repr::Nil => Vec::new(),
        Repr::Map(map) => map.entries().iter().map(|(key, _)| key.clone()).collect(),
        Repr::Record(record) => record
            .ty()
            .fields
            .iter()
            .map(|(field, _)| Value(Repr::Keyword(*field)))
            .collect(),
        _ => return Err(argument("keys", "map or record", &args[0])),
    };

    nil_if_empty(interp, keys)
}

fn vals(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let vals = match &args[0].0 {
        Repr::Nil => Vec::new(),
        Repr::Map(map) => map
            .entries()
            .iter()
            .map(|(_, value)| value.clone())
            .collect(),
        Repr::Record(record) => record.fields().to_vec(),
        _ => return Err(argument("vals", "map or record", &args[0])),
    };

    nil_if_empty(interp, vals)
}

fn merge(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let mut out: Option<Value> = None;
    for arg in args {
        out = match (out, &arg.0) {
            (out, Repr::Nil) => out,
            (None, Repr::Map(_) | Repr::Record(_)) => Some(arg.clone()),
            (Some(Value(Repr::Map(base))), Repr::Map(map)) => {
                let mut entries = base.entries().to_vec();
                for (key, value) in map.entries() {
                    put(interp, &mut entries, key.clone(), value.clone())?;
                }

                Some(map_of(interp, entries, base.meta().cloned())?)
            }
            (Some(base @ Value(Repr::Record(_))), Repr::Map(map)) => {
                let mut acc = base;
                for (key, value) in map.entries() {
                    acc = assoc_one(interp, &acc, key, value)?;
                }

                Some(acc)
            }
            _ => return Err(argument("merge", "maps", arg)),
        };
    }

    Ok(out.unwrap_or(Value::NIL))
}

fn contains(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let (coll, key) = (&args[0], &args[1]);

    let found = match &coll.0 {
        Repr::Nil => false,
        Repr::Map(map) => map.get(key, &mut interp.meter)?.is_some(),
        Repr::Set(set) => set.contains(key, &mut interp.meter)?,
        Repr::Record(record) => {
            check::needs(interp, "contains?", "key", key)?;

            record.get(key).is_some()
        }
        Repr::Vector(seq) => {
            check::needs(interp, "contains?", "key", key)?;

            index("contains?", key).is_ok_and(|at| at < seq.items().len())
        }
        _ => return Err(argument("contains?", "map, set, vector or record", coll)),
    };

    Ok(Value::bit(found))
}

fn hash_map(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let pairs = paired("hash-map", args)?;

    let mut entries = Vec::with_capacity(pairs.len() / 2);
    for pair in pairs.chunks(2) {
        put(interp, &mut entries, pair[0].clone(), pair[1].clone())?;
    }

    map_of(interp, entries, None)
}

fn hash_set(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let mut members = Vec::with_capacity(args.len());
    for item in args {
        insert(interp, &mut members, item)?;
    }

    set_of(interp, members, None)
}

fn set(interp: &mut Interpreter, args: &[Value], _: Span) -> Result<Value> {
    let items = seq_items("set", &args[0])?;

    let mut members = Vec::with_capacity(items.len());
    for item in items.iter() {
        insert(interp, &mut members, item)?;
    }

    set_of(interp, members, None)
}

fn item_or_nil(op: &'static str, coll: &Value, at: usize) -> Result<Value> {
    let items = Source::of(op, coll)?;

    match at < items.len() {
        true => items.get(at),
        false => Ok(Value::NIL),
    }
}

fn length(op: &'static str, value: &Value) -> Result<usize> {
    match &value.0 {
        Repr::Nil => Ok(0),
        Repr::List(seq) | Repr::Vector(seq) => Ok(seq.items().len()),
        Repr::Set(set) => Ok(set.items().len()),
        Repr::Map(map) => Ok(map.entries().len()),
        Repr::Str(text) => Ok(text.chars().count()),
        _ => Err(argument(op, "collection or string", value)),
    }
}

fn amount(op: &'static str, value: &Value) -> Result<usize> {
    match &value.0 {
        Repr::Int(int) if int.negative() => Ok(0),
        Repr::Int(int) => Ok(usize::try_from(int.magnitude()).unwrap_or(usize::MAX)),
        Repr::Word(word) => Ok(usize::try_from(word.bits()).unwrap_or(usize::MAX)),
        _ => Err(argument(op, "count", value)),
    }
}

fn int(op: &'static str, value: &Value) -> Result<Static> {
    match value.0 {
        Repr::Int(int) => Ok(int),
        _ => Err(argument(op, "static integers", value)),
    }
}

fn distance(high: Static, low: Static, step: Static) -> usize {
    high.sub(low)
        .map(|span| span.magnitude().div_ceil(step.magnitude()))
        .and_then(|count| usize::try_from(count).ok())
        .unwrap_or(usize::MAX)
}

fn join(words: &[Word]) -> Result<Value> {
    let mut width = 0u32;
    let mut bits = 0u64;

    for word in words {
        let next = width + u32::from(word.width());

        if next > 64 {
            return Err(Fault::WordWidth.into());
        }

        bits |= word.bits() << width;
        width = next;
    }

    Ok(Value(Repr::Word(Word::new(width as u8, bits))))
}

fn conj_all(
    interp: &mut Interpreter,
    op: &'static str,
    coll: &Value,
    items: &[Value],
) -> Result<Value> {
    if items.is_empty() {
        return Ok(coll.clone());
    }

    match &coll.0 {
        Repr::Nil | Repr::List(_) => {
            let old = seq_items(op, coll)?;

            let mut out = Vec::with_capacity(old.len() + items.len());
            out.extend(items.iter().rev().cloned());
            out.extend(old.iter().cloned());

            list(interp, out)
        }
        Repr::Vector(seq) => {
            let mut out = Vec::with_capacity(seq.items().len() + items.len());
            out.extend(seq.items().iter().cloned());
            out.extend(items.iter().cloned());

            interp.allocate(out.len())?;

            Ok(Value(Repr::Vector(Seq::new(out, seq.meta().cloned())?)))
        }
        Repr::Set(set) => {
            let mut members = set.items().to_vec();
            for item in items {
                insert(interp, &mut members, item)?;
            }

            set_of(interp, members, set.meta().cloned())
        }
        Repr::Map(map) => {
            let mut entries = map.entries().to_vec();
            for item in items {
                put_entry(interp, op, &mut entries, item)?;
            }

            map_of(interp, entries, map.meta().cloned())
        }
        _ => Err(argument(op, "collection", coll)),
    }
}

/// Runs `(map f a b)` for `f` one of `+ - xor *`, and `(map inv a)`,
/// as packed field operations when every item lies in one field.
fn lanes(f: &Value, colls: &[Value]) -> Result<Option<Vec<Value>>> {
    let Repr::Fn(function) = &f.0 else {
        return Ok(None);
    };

    let Function::Builtin(builtin) = &**function else {
        return Ok(None);
    };

    let fields = match (builtin.name, colls) {
        ("+" | "-" | "xor", [a, b]) => pairwise(Lanes::Add, a, b),
        ("*", [a, b]) => pairwise(Lanes::Mul, a, b),
        ("inv", [a]) => match elements(a) {
            Some((tower, a)) => Some(invert_all(tower, &a).ok_or(Fault::DivideByZero)?),
            None => None,
        },
        _ => None,
    };

    Ok(fields.map(|fields| {
        fields
            .into_iter()
            .map(|field| Value(Repr::Field(field)))
            .collect()
    }))
}

fn pairwise(op: Lanes, a: &Value, b: &Value) -> Option<Vec<Field>> {
    let (tower, a) = elements(a)?;
    let (other, b) = elements(b)?;

    (tower == other).then(|| combine(tower, op, &a, &b))
}

fn elements(coll: &Value) -> Option<(Tower, Vec<Field>)> {
    let items = match &coll.0 {
        Repr::List(seq) | Repr::Vector(seq) => seq.items(),
        _ => return None,
    };

    let tower = match items.first()?.0 {
        Repr::Field(field) => field.tower(),
        _ => return None,
    };

    let fields = items
        .iter()
        .map(|item| match item.0 {
            Repr::Field(field) if field.tower() == tower => Some(field),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;

    Some((tower, fields))
}

fn assoc_one(interp: &mut Interpreter, coll: &Value, key: &Value, value: &Value) -> Result<Value> {
    match &coll.0 {
        Repr::Nil => map_of(interp, vec![(key.clone(), value.clone())], None),
        Repr::Map(map) => {
            interp.allocate((map.entries().len() + 1) * 2)?;

            Ok(Value(Repr::Map(map.assoc(
                key.clone(),
                value.clone(),
                &mut interp.meter,
            )?)))
        }
        Repr::Vector(seq) => {
            let at = index("assoc", key)?;

            let mut items = seq.items().to_vec();
            match at.cmp(&items.len()) {
                Ordering::Less => items[at] = value.clone(),
                Ordering::Equal => items.push(value.clone()),
                Ordering::Greater => {
                    return Err(Fault::Index {
                        index: at as u64,
                        count: items.len() as u64,
                    }
                    .into());
                }
            }

            interp.allocate(items.len())?;

            Ok(Value(Repr::Vector(Seq::new(items, seq.meta().cloned())?)))
        }
        Repr::Record(record) => {
            let Repr::Keyword(field) = key.0 else {
                return Err(argument("assoc", "field keyword", key));
            };

            let at = record
                .ty()
                .position(key)
                .ok_or(Fault::UnknownField(field))?;

            let ty = record.ty().fields[at].1.clone();

            let mut fields = record.fields().to_vec();
            fields[at] = coerce(interp, &ty, value.clone())?;

            Ok(Value(Repr::Record(Record::new(
                record.ty().clone(),
                fields,
            )?)))
        }
        _ => Err(argument("assoc", "map, vector or record", coll)),
    }
}

fn descend(
    interp: &mut Interpreter,
    op: &'static str,
    coll: &Value,
    path: &[Value],
) -> Result<Vec<Value>> {
    let mut colls = vec![coll.clone()];
    for key in &path[..path.len().saturating_sub(1)] {
        let inner = match colls.last() {
            Some(outer) => lookup(interp, op, outer, key)?.unwrap_or(Value::NIL),
            None => Value::NIL,
        };

        colls.push(inner);
    }

    Ok(colls)
}

fn rebuild(
    interp: &mut Interpreter,
    colls: &[Value],
    path: &[Value],
    value: Value,
) -> Result<Value> {
    let mut inner = value;
    for (coll, key) in colls.iter().zip(path).rev() {
        inner = assoc_one(interp, coll, key, &inner)?;
    }

    Ok(inner)
}

fn key_path<'a>(op: &'static str, path: &'a Value) -> Result<Cow<'a, [Value]>> {
    let keys = seq_items(op, path)?;

    match keys.len() {
        0 => Err(argument(op, "non-empty key path", path)),
        len if len > usize::from(MAX_DEPTH) => Err(Fault::TooDeep.into()),
        _ => Ok(keys),
    }
}

fn paired<'a>(op: &'static str, items: &'a [Value]) -> Result<&'a [Value]> {
    match items.split_last() {
        Some((last, _)) if !items.len().is_multiple_of(2) => {
            Err(argument(op, "keys and values in pairs", last))
        }
        _ => Ok(items),
    }
}

fn put(
    interp: &mut Interpreter,
    entries: &mut Vec<(Value, Value)>,
    key: Value,
    value: Value,
) -> Result<()> {
    for entry in entries.iter_mut() {
        if key_eq(&entry.0, &key, &mut interp.meter)? {
            entry.1 = value;
            return Ok(());
        }
    }

    entries.push((key, value));

    Ok(())
}

fn put_entry(
    interp: &mut Interpreter,
    op: &'static str,
    entries: &mut Vec<(Value, Value)>,
    item: &Value,
) -> Result<()> {
    match &item.0 {
        Repr::Vector(seq) => match seq.items() {
            [key, value] => put(interp, entries, key.clone(), value.clone()),
            _ => Err(argument(op, "[key value] vector or map", item)),
        },
        Repr::Map(map) => {
            for (key, value) in map.entries() {
                put(interp, entries, key.clone(), value.clone())?;
            }

            Ok(())
        }
        Repr::Nil => Ok(()),
        _ => Err(argument(op, "[key value] vector or map", item)),
    }
}

fn insert(interp: &mut Interpreter, members: &mut Vec<Value>, item: &Value) -> Result<()> {
    for member in members.iter() {
        if key_eq(member, item, &mut interp.meter)? {
            return Ok(());
        }
    }

    members.push(item.clone());

    Ok(())
}

fn map_of(
    interp: &mut Interpreter,
    entries: Vec<(Value, Value)>,
    meta: Option<Rc<Meta>>,
) -> Result<Value> {
    interp.allocate(entries.len() * 2)?;

    Ok(Value(Repr::Map(Map::new(entries, meta)?)))
}

fn set_of(interp: &mut Interpreter, members: Vec<Value>, meta: Option<Rc<Meta>>) -> Result<Value> {
    interp.allocate(members.len())?;

    Ok(Value(Repr::Set(Set::new(members, meta)?)))
}

fn nil_if_empty(interp: &mut Interpreter, items: Vec<Value>) -> Result<Value> {
    match items.is_empty() {
        true => Ok(Value::NIL),
        false => list(interp, items),
    }
}
