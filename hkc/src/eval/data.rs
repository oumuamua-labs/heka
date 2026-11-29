// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::rc::Rc;

use crate::rt::field::Tower;
use crate::source::{SourceMap, Span};
use crate::syntax::SyntaxError;
use crate::syntax::forest::{Datum, Forest, Int, Items, Kind, Quote, Radix, Sym};

use super::fault::{Error, Fault, Result, Tag};
use super::types::{Record, Type, uint_name};
use super::value::{Field, Map, Meta, Repr, Seq, Set, Static, Symbol, Text, Value, Word, key_eq};
use super::{Interpreter, Meter};

/// Holds where a build reads names from, and the node
/// count its forest stops at, which `items` reports.
#[derive(Clone, Copy)]
struct Output<'a> {
    names: Option<&'a Forest>,
    limit: usize,
    items: usize,
}

/// Converts a datum of the interpreter's forest into a value,
/// keeping the span and metadata of every symbol and collection.
pub(crate) fn value(interp: &mut Interpreter, datum: Datum) -> Result<Value> {
    match interp.forest.kind(datum) {
        Kind::Nil => Ok(Value::NIL),
        Kind::Bool(on) => Ok(Value::bit(on)),
        Kind::Int(int) => Ok(Value::int(Static::new(int.negative(), int.magnitude()))),
        Kind::Str(text) => Ok(Value(Repr::Str(Text::new(interp.forest.text(text))))),
        Kind::Keyword(name) => Ok(Value(Repr::Keyword(name))),
        Kind::Symbol(name) => from_symbol(interp, datum, name),
        Kind::List(items) => from_list(interp, datum, items),
        Kind::Vector(items) => from_vector(interp, datum, items),
        Kind::Map(items) => from_map(interp, datum, items),
        Kind::Set(items) => from_set(interp, datum, items),
        Kind::AnonFn(items) => anon_fn(interp, datum, items),
        Kind::Quoted(quote, inner) => from_quoted(interp, datum, quote, inner),
    }
}

/// Writes a value into the interpreter's forest as a datum,
/// giving `span` to every part that carries no span of its own.
pub(crate) fn datum(interp: &mut Interpreter, value: &Value, span: Span) -> Result<Datum> {
    let start = interp.forest.size();

    let out = Output {
        names: None,
        limit: start.saturating_add(interp.limits.items),
        items: interp.limits.items,
    };

    let datum = build(&mut interp.forest, out, value, span)?;
    let nodes = (interp.forest.size() - start) as u64;

    interp.charge(nodes)?;
    interp.meter.grow(nodes)?;

    Ok(datum)
}

/// Converts the items of a call form after its head:
/// the arguments a macro receives.
pub(crate) fn arguments(interp: &mut Interpreter, datum: Datum, span: Span) -> Result<Vec<Value>> {
    let Kind::List(items) = interp.forest.kind(datum) else {
        return Err(Error::from(Fault::Form("macro call", "list")).at(span));
    };

    let count = interp.forest.items(items).len();

    let mut args = Vec::with_capacity(count.saturating_sub(1));
    for index in 1..count {
        let item = interp.forest.items(items)[index];
        args.push(value(interp, item)?);
    }

    Ok(args)
}

/// Prints a value as Heka data, writing words,
/// field elements and records as `as` casts.
pub(crate) fn print(interp: &Interpreter, value: &Value) -> Result<String> {
    let mut forest = Forest::default();
    let mut sources = SourceMap::default();

    let file = sources
        .load("value", Vec::new())
        .map_err(|_| Error::from(Fault::Full))?;

    let span = Span {
        file,
        start: 0,
        end: 0,
    };

    let out = Output {
        names: Some(&interp.forest),
        limit: interp.limits.items,
        items: interp.limits.items,
    };

    let datum = build(&mut forest, out, value, span).map_err(|error| unprintable(error, value))?;

    Ok(forest.display(datum).to_string())
}

/// Counts the parameters a `#(...)` body names: the
/// highest `%n`, with `%` as `%1`, and whether it reads `%&`.
pub(crate) fn percents(forest: &Forest, items: Items) -> (u32, bool) {
    let mut count = 0;
    let mut rest = false;

    for &item in forest.items(items) {
        scan(forest, item, &mut count, &mut rest);
    }

    (count, rest)
}

fn from_symbol(interp: &mut Interpreter, datum: Datum, name: Sym) -> Result<Value> {
    let meta = meta(interp, datum)?;

    Ok(Value(Repr::Symbol(Symbol { name, meta })))
}

fn from_list(interp: &mut Interpreter, datum: Datum, items: Items) -> Result<Value> {
    let meta = meta(interp, datum)?;
    let items = values(interp, items)?;

    Ok(Value(Repr::List(Seq::new(items, meta)?)))
}

fn from_vector(interp: &mut Interpreter, datum: Datum, items: Items) -> Result<Value> {
    let meta = meta(interp, datum)?;
    let items = values(interp, items)?;

    Ok(Value(Repr::Vector(Seq::new(items, meta)?)))
}

fn from_map(interp: &mut Interpreter, datum: Datum, items: Items) -> Result<Value> {
    let meta = meta(interp, datum)?;
    let items = values(interp, items)?;
    let entries = entries(items, interp.forest.span(datum), &mut interp.meter)?;

    Ok(Value(Repr::Map(Map::new(entries, meta)?)))
}

fn from_set(interp: &mut Interpreter, datum: Datum, items: Items) -> Result<Value> {
    let meta = meta(interp, datum)?;
    let items = values(interp, items)?;
    let members = members(items, interp.forest.span(datum), &mut interp.meter)?;

    Ok(Value(Repr::Set(Set::new(members, meta)?)))
}

fn from_quoted(
    interp: &mut Interpreter,
    datum: Datum,
    quote: Quote,
    inner: Datum,
) -> Result<Value> {
    let head = match quote {
        Quote::Plain => interp.known.quote,
        Quote::Syntax => interp.known.syntax_quote,
        Quote::Unquote => interp.known.unquote,
        Quote::Splice => interp.known.splice,
    };

    let inner = value(interp, inner)?;
    let items = vec![Value(Repr::Symbol(Symbol::plain(head))), inner];

    Ok(Value(Repr::List(Seq::new(
        items,
        spanned(interp.forest.span(datum)),
    )?)))
}

fn values(interp: &mut Interpreter, items: Items) -> Result<Vec<Value>> {
    let count = interp.forest.items(items).len();

    let mut values = Vec::with_capacity(count);
    for index in 0..count {
        let item = interp.forest.items(items)[index];
        values.push(value(interp, item)?);
    }

    Ok(values)
}

fn meta(interp: &mut Interpreter, datum: Datum) -> Result<Option<Rc<Meta>>> {
    let span = interp.forest.span(datum);
    let count = interp.forest.meta(datum).len();

    let mut forms = Vec::with_capacity(count);
    for index in 0..count {
        let form = interp.forest.meta(datum)[index];
        forms.push(value(interp, form)?);
    }

    Ok(Some(Rc::new(Meta {
        span: Some(span),
        forms,
    })))
}

fn spanned(span: Span) -> Option<Rc<Meta>> {
    Some(Rc::new(Meta {
        span: Some(span),
        forms: Vec::new(),
    }))
}

fn entries(items: Vec<Value>, span: Span, meter: &mut Meter) -> Result<Vec<(Value, Value)>> {
    let mut entries: Vec<(Value, Value)> = Vec::with_capacity(items.len() / 2);
    let mut items = items.into_iter();

    while let (Some(key), Some(value)) = (items.next(), items.next()) {
        for (other, _) in &entries {
            if key_eq(other, &key, meter)? {
                return Err(Error::from(Fault::Duplicate).at(span));
            }
        }

        entries.push((key, value));
    }

    Ok(entries)
}

fn members(items: Vec<Value>, span: Span, meter: &mut Meter) -> Result<Vec<Value>> {
    let mut members: Vec<Value> = Vec::with_capacity(items.len());
    for item in items {
        for other in &members {
            if key_eq(other, &item, meter)? {
                return Err(Error::from(Fault::Duplicate).at(span));
            }
        }

        members.push(item);
    }

    Ok(members)
}

fn anon_fn(interp: &mut Interpreter, datum: Datum, items: Items) -> Result<Value> {
    let span = interp.forest.span(datum);
    let (count, rest) = percents(&interp.forest, items);

    let mut params = Vec::with_capacity(count as usize + 2);
    for index in 1..=count {
        params.push(Value(Repr::Symbol(Symbol::plain(
            interp.intern(&format!("%{index}"))?,
        ))));
    }

    if rest {
        params.push(Value(Repr::Symbol(Symbol::plain(interp.known.amp))));
        params.push(Value(Repr::Symbol(Symbol::plain(interp.intern("%&")?))));
    }

    let percent = interp.intern("%")?;
    let first = interp.intern("%1")?;

    let body = renamed(&values(interp, items)?, percent, first)?;

    let items = vec![
        Value(Repr::Symbol(Symbol::plain(interp.known.fn_))),
        Value(Repr::Vector(Seq::new(params, None)?)),
        Value(Repr::List(Seq::new(body, spanned(span))?)),
    ];

    Ok(Value(Repr::List(Seq::new(items, spanned(span))?)))
}

fn rename(value: &Value, from: Sym, to: Sym) -> Result<Value> {
    match &value.0 {
        Repr::Symbol(symbol) if symbol.name == from => Ok(Value(Repr::Symbol(Symbol {
            name: to,
            meta: symbol.meta.clone(),
        }))),
        Repr::List(seq) => Ok(Value(Repr::List(Seq::new(
            renamed(seq.items(), from, to)?,
            seq.meta().cloned(),
        )?))),
        Repr::Vector(seq) => Ok(Value(Repr::Vector(Seq::new(
            renamed(seq.items(), from, to)?,
            seq.meta().cloned(),
        )?))),
        Repr::Map(map) => {
            let mut entries = Vec::with_capacity(map.entries().len());
            for (key, value) in map.entries() {
                entries.push((rename(key, from, to)?, rename(value, from, to)?));
            }

            Ok(Value(Repr::Map(Map::new(entries, map.meta().cloned())?)))
        }
        Repr::Set(set) => Ok(Value(Repr::Set(Set::new(
            renamed(set.items(), from, to)?,
            set.meta().cloned(),
        )?))),
        _ => Ok(value.clone()),
    }
}

fn renamed(items: &[Value], from: Sym, to: Sym) -> Result<Vec<Value>> {
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        out.push(rename(item, from, to)?);
    }

    Ok(out)
}

fn scan(forest: &Forest, datum: Datum, count: &mut u32, rest: &mut bool) {
    match forest.kind(datum) {
        Kind::Symbol(sym) => match forest.name(sym) {
            "%" => *count = (*count).max(1),
            "%&" => *rest = true,
            name => {
                if let Some(index) = name
                    .strip_prefix('%')
                    .and_then(|digits| digits.parse::<u32>().ok())
                    .filter(|index| (1..=20).contains(index))
                {
                    *count = (*count).max(index);
                }
            }
        },
        Kind::List(items)
        | Kind::Vector(items)
        | Kind::Map(items)
        | Kind::Set(items)
        | Kind::AnonFn(items) => {
            for &item in forest.items(items) {
                scan(forest, item, count, rest);
            }
        }
        Kind::Quoted(_, inner) => scan(forest, inner, count, rest),
        Kind::Nil | Kind::Bool(_) | Kind::Int(_) | Kind::Str(_) | Kind::Keyword(_) => {}
    }

    for &meta in forest.meta(datum) {
        scan(forest, meta, count, rest);
    }
}

fn build(forest: &mut Forest, out: Output<'_>, value: &Value, span: Span) -> Result<Datum> {
    if forest.size() >= out.limit {
        return Err(Error::from(Fault::Items(out.items as u64)).at(span));
    }

    match &value.0 {
        Repr::Nil => forest.nil(span).map_err(|error| syntax(error, span)),
        Repr::Int(int) => build_int(forest, *int, span),
        Repr::Word(word) => build_word(forest, out, *word, span),
        Repr::Field(field) => build_field(forest, out, *field, span),
        Repr::Str(text) => forest
            .string(text, span)
            .map_err(|error| syntax(error, span)),
        Repr::Keyword(name) => build_keyword(forest, out, *name, span),
        Repr::Symbol(symbol) => build_symbol(forest, out, symbol, span),
        Repr::List(seq) => build_seq(forest, out, seq, span, Forest::list),
        Repr::Vector(seq) => build_seq(forest, out, seq, span, Forest::vector),
        Repr::Map(map) => build_map(forest, out, map, span),
        Repr::Set(set) => build_set(forest, out, set, span),
        Repr::Fn(_) => Err(Error::from(Fault::NotData(Tag::Fn)).at(span)),
        Repr::Type(ty) => type_form(forest, out, ty, span),
        Repr::Record(record) => build_record(forest, out, record, span),
        Repr::Term(_) => Err(Error::from(Fault::NotData(Tag::of(value))).at(span)),
    }
}

fn build_int(forest: &mut Forest, int: Static, span: Span) -> Result<Datum> {
    let int = Int::new(int.negative(), int.magnitude(), Radix::Decimal);

    forest.int(int, span).map_err(|error| syntax(error, span))
}

fn build_word(forest: &mut Forest, out: Output<'_>, word: Word, span: Span) -> Result<Datum> {
    if word.width() == 1 {
        return forest
            .boolean(word.bits() == 1, span)
            .map_err(|error| syntax(error, span));
    }

    let ty = type_form(forest, out, &Type::Uint(word.width()), span)?;
    let bits = Int::new(false, u128::from(word.bits()), Radix::Decimal);
    let bits = forest
        .int(bits, span)
        .map_err(|error| syntax(error, span))?;

    cast_form(forest, ty, bits, span)
}

fn build_field(forest: &mut Forest, out: Output<'_>, field: Field, span: Span) -> Result<Datum> {
    let ty = type_form(forest, out, &Type::Field(field.tower()), span)?;

    let value = match field.coordinates() {
        [low, 0] => forest
            .int(Int::new(false, low, Radix::Hex), span)
            .map_err(|error| syntax(error, span))?,
        [low, high] => {
            let half = |coordinates| Field::from_coordinates(Tower::B128, [coordinates, 0]);

            let halves = [
                build_field(forest, out, half(low), span)?,
                build_field(forest, out, half(high), span)?,
            ];

            forest
                .vector(&halves, span)
                .map_err(|error| syntax(error, span))?
        }
    };

    cast_form(forest, ty, value, span)
}

fn build_keyword(forest: &mut Forest, out: Output<'_>, name: Sym, span: Span) -> Result<Datum> {
    let name = name_of(forest, out.names, name);

    forest
        .keyword(&name, span)
        .map_err(|error| syntax(error, span))
}

fn build_symbol(
    forest: &mut Forest,
    out: Output<'_>,
    symbol: &Symbol,
    span: Span,
) -> Result<Datum> {
    let span = symbol.span().unwrap_or(span);
    let name = name_of(forest, out.names, symbol.name);
    let datum = forest
        .symbol(&name, span)
        .map_err(|error| syntax(error, span))?;

    with_meta(forest, out, symbol.meta.as_ref(), datum, span)
}

fn build_seq(
    forest: &mut Forest,
    out: Output<'_>,
    seq: &Seq,
    span: Span,
    make: fn(&mut Forest, &[Datum], Span) -> core::result::Result<Datum, SyntaxError>,
) -> Result<Datum> {
    let span = seq.span().unwrap_or(span);

    let mut items = Vec::with_capacity(seq.items().len());
    for item in seq.items() {
        items.push(build(forest, out, item, span)?);
    }

    let datum = make(forest, &items, span).map_err(|error| syntax(error, span))?;

    with_meta(forest, out, seq.meta(), datum, span)
}

fn build_map(forest: &mut Forest, out: Output<'_>, map: &Map, span: Span) -> Result<Datum> {
    let mut items = Vec::with_capacity(map.entries().len() * 2);
    for (key, value) in map.entries() {
        items.push(build(forest, out, key, span)?);
        items.push(build(forest, out, value, span)?);
    }

    let datum = forest
        .map(&items, span)
        .map_err(|error| syntax(error, span))?;

    with_meta(forest, out, map.meta(), datum, span)
}

fn build_set(forest: &mut Forest, out: Output<'_>, set: &Set, span: Span) -> Result<Datum> {
    let mut items = Vec::with_capacity(set.items().len());
    for item in set.items() {
        items.push(build(forest, out, item, span)?);
    }

    let datum = forest
        .set(&items, span)
        .map_err(|error| syntax(error, span))?;

    with_meta(forest, out, set.meta(), datum, span)
}

fn build_record(
    forest: &mut Forest,
    out: Output<'_>,
    record: &Record,
    span: Span,
) -> Result<Datum> {
    let ty = type_form(forest, out, &Type::Struct(record.ty().clone()), span)?;

    let mut items = Vec::with_capacity(record.fields().len() * 2);
    for ((field, _), value) in record.ty().fields.iter().zip(record.fields()) {
        let field = name_of(forest, out.names, *field);
        let key = forest
            .keyword(&field, span)
            .map_err(|error| syntax(error, span))?;

        items.push(key);
        items.push(build(forest, out, value, span)?);
    }

    let fields = forest
        .map(&items, span)
        .map_err(|error| syntax(error, span))?;

    cast_form(forest, ty, fields, span)
}

fn type_form(forest: &mut Forest, out: Output<'_>, ty: &Type, span: Span) -> Result<Datum> {
    let syntax = |error: SyntaxError| Error::from(Fault::Syntax(error)).at(span);

    match ty {
        Type::Uint(width @ (1 | 8 | 16 | 32 | 64)) => {
            forest.symbol(&uint_name(*width), span).map_err(syntax)
        }
        Type::Uint(width) => {
            let head = forest.symbol("u", span).map_err(syntax)?;
            let width = forest
                .int(Int::new(false, u128::from(*width), Radix::Decimal), span)
                .map_err(syntax)?;

            forest.list(&[head, width], span).map_err(syntax)
        }
        Type::Field(tower) => forest.symbol(tower.name(), span).map_err(syntax),
        Type::Struct(ty) => {
            let name = format!(
                "{}/{}",
                name_of(forest, out.names, ty.ns),
                name_of(forest, out.names, ty.name)
            );

            let head = forest.symbol(&name, span).map_err(syntax)?;

            match ty.family {
                Some(_) => {
                    let mut items = vec![head];
                    for arg in &ty.args {
                        items.push(build(forest, out, arg, span)?);
                    }

                    forest.list(&items, span).map_err(syntax)
                }
                None => Ok(head),
            }
        }
        Type::Family(family) => {
            let name = format!(
                "{}/{}",
                name_of(forest, out.names, family.ns),
                name_of(forest, out.names, family.name)
            );

            forest.symbol(&name, span).map_err(syntax)
        }
    }
}

fn cast_form(forest: &mut Forest, ty: Datum, value: Datum, span: Span) -> Result<Datum> {
    let syntax = |error: SyntaxError| Error::from(Fault::Syntax(error)).at(span);
    let head = forest.symbol("as", span).map_err(syntax)?;

    forest.list(&[head, ty, value], span).map_err(syntax)
}

fn with_meta(
    forest: &mut Forest,
    out: Output<'_>,
    meta: Option<&Rc<Meta>>,
    datum: Datum,
    span: Span,
) -> Result<Datum> {
    let Some(meta) = meta.filter(|meta| !meta.forms.is_empty()) else {
        return Ok(datum);
    };

    let mut forms = Vec::with_capacity(meta.forms.len());
    for form in &meta.forms {
        forms.push(build(forest, out, form, span)?);
    }

    forest
        .with_meta(&forms, datum)
        .map_err(|error| syntax(error, span))
}

fn name_of(forest: &Forest, names: Option<&Forest>, sym: Sym) -> String {
    names.unwrap_or(forest).name(sym).to_owned()
}

fn syntax(error: SyntaxError, span: Span) -> Error {
    Error::from(Fault::Syntax(error)).at(span)
}

fn unprintable(error: Error, value: &Value) -> Error {
    let fault = match error.fault {
        Fault::NotData(tag) => Fault::Unprintable(tag),
        Fault::Syntax(syntax) => Fault::Unreadable(Tag::of(value), syntax),
        fault => fault,
    };

    Error::from(fault)
}
