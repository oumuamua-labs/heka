// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::eval::Interpreter;
use crate::eval::fault::{Error, Fault, Result};
use crate::source::Span;
use crate::syntax::SyntaxError;
use crate::syntax::forest::{Datum, Kind, Quote};

use super::Builtin;

pub(super) static BUILTINS: &[Builtin] = &[
    Builtin::syntax("defn", defn),
    Builtin::syntax("defn-", defn_private),
    Builtin::syntax("defnative", defnative),
    Builtin::syntax("->", thread_first),
    Builtin::syntax("->>", thread_last),
    Builtin::syntax("when", when),
    Builtin::syntax("when-not", when_not),
    Builtin::syntax("if-not", if_not),
    Builtin::syntax("cond", cond),
    Builtin::syntax("case", case),
    Builtin::syntax("comment", comment),
];

fn defn(interp: &mut Interpreter, datum: Datum, span: Span) -> Result<Datum> {
    define(interp, datum, span, false)
}

fn defn_private(interp: &mut Interpreter, datum: Datum, span: Span) -> Result<Datum> {
    define(interp, datum, span, true)
}

fn defnative(interp: &mut Interpreter, datum: Datum, span: Span) -> Result<Datum> {
    const SHAPE: &str = "name, typed parameter vector, `->`, result type and `{:rust path}`";

    let items = items(interp, datum);

    let [head, name, params, arrow, result, options] = items[..] else {
        return Err(form("defnative", SHAPE));
    };

    let arrowed = matches!(
        interp.forest.kind(arrow),
        Kind::Symbol(sym) if interp.forest.name(sym) == "->"
    );

    let (Kind::Symbol(_), Kind::Vector(params), true) = (
        interp.forest.kind(name),
        interp.forest.kind(params),
        arrowed,
    ) else {
        return Err(form("defnative", SHAPE));
    };

    let mut types = Vec::with_capacity(interp.forest.items(params).len());
    for &param in interp.forest.items(params) {
        match (interp.forest.kind(param), interp.forest.meta(param)) {
            (Kind::Symbol(_), &[ty])
                if !matches!(interp.forest.kind(ty), Kind::Keyword(_) | Kind::Map(_)) =>
            {
                types.push(ty)
            }
            _ => {
                return Err(form(
                    "defnative",
                    "symbol with one type annotation and no other metadata for each parameter",
                ));
            }
        }
    }

    let path = match interp.forest.kind(options) {
        Kind::Map(entries) => match interp.forest.items(entries) {
            &[key, path] => {
                let keyed = matches!(
                    interp.forest.kind(key),
                    Kind::Keyword(sym) if interp.forest.name(sym) == "rust"
                );

                match (keyed, interp.forest.kind(path)) {
                    (true, Kind::Symbol(_)) => Some(path),
                    _ => None,
                }
            }
            _ => None,
        },
        _ => None,
    };

    let Some(path) = path else {
        return Err(form(
            "defnative",
            "`{:rust path}` naming the native's Rust path",
        ));
    };

    let head_span = interp.forest.span(head);
    let path_span = interp.forest.span(path);
    let params_span = interp.forest.span(items[2]);

    let native = symbol(interp, "heka.core/native", head_span)?;

    let quoted = interp
        .forest
        .quoted(Quote::Plain, path, path_span)
        .map_err(|error| syntax(error, path_span))?;

    let types = interp
        .forest
        .vector(&types, params_span)
        .map_err(|error| syntax(error, params_span))?;

    let call = list(interp, &[native, quoted, types, result], span)?;
    let def = symbol(interp, "def", head_span)?;

    list(interp, &[def, name, call], span)
}

fn thread_first(interp: &mut Interpreter, datum: Datum, _: Span) -> Result<Datum> {
    thread(interp, datum, false)
}

fn thread_last(interp: &mut Interpreter, datum: Datum, _: Span) -> Result<Datum> {
    thread(interp, datum, true)
}

fn when(interp: &mut Interpreter, datum: Datum, span: Span) -> Result<Datum> {
    conditional(interp, datum, span, "when", false)
}

fn when_not(interp: &mut Interpreter, datum: Datum, span: Span) -> Result<Datum> {
    conditional(interp, datum, span, "when-not", true)
}

fn if_not(interp: &mut Interpreter, datum: Datum, span: Span) -> Result<Datum> {
    let items = items(interp, datum);

    let (head, test, then, otherwise) = match items[..] {
        [head, test, then] => (head, test, then, None),
        [head, test, then, otherwise] => (head, test, then, Some(otherwise)),
        _ => return Err(form("if-not", "test, branch and optional other branch")),
    };

    let head_span = interp.forest.span(head);
    let if_ = symbol(interp, "if", head_span)?;

    let otherwise = match otherwise {
        Some(otherwise) => otherwise,
        None => nil(interp, span)?,
    };

    list(interp, &[if_, test, otherwise, then], span)
}

fn cond(interp: &mut Interpreter, datum: Datum, span: Span) -> Result<Datum> {
    let items = items(interp, datum);

    let Some((&head, clauses)) = items.split_first() else {
        return Err(form("cond", "tests and expressions in pairs"));
    };

    if !clauses.len().is_multiple_of(2) {
        return Err(form("cond", "tests and expressions in pairs"));
    }

    let [test, then, rest @ ..] = clauses else {
        return nil(interp, span);
    };

    let head_span = interp.forest.span(head);
    let test_span = interp.forest.span(*test);

    let if_ = symbol(interp, "if", head_span)?;

    let otherwise = match rest.is_empty() {
        true => nil(interp, span)?,
        false => {
            let mut tail = Vec::with_capacity(rest.len() + 1);
            tail.push(symbol(interp, "heka.core/cond", head_span)?);
            tail.extend_from_slice(rest);

            list(interp, &tail, span)?
        }
    };

    list(interp, &[if_, *test, *then, otherwise], test_span)
}

fn case(interp: &mut Interpreter, datum: Datum, span: Span) -> Result<Datum> {
    let items = items(interp, datum);

    let [head, subject, clauses @ ..] = &items[..] else {
        return Err(form("case", "value and clauses"));
    };

    let head_span = interp.forest.span(*head);

    interp.gensyms += 1;

    let name = format!("case__{}__auto__", interp.gensyms);
    let local = symbol(interp, &name, head_span)?;

    let (pairs, default) = match clauses.len().is_multiple_of(2) {
        true => (clauses, None),
        false => (&clauses[..clauses.len() - 1], clauses.last().copied()),
    };

    let default = match default {
        Some(default) => default,
        None => unmatched(interp, span)?,
    };

    let mut chain = Vec::with_capacity(pairs.len() + 3);
    chain.push(symbol(interp, "heka.core/cond", head_span)?);

    for pair in pairs.chunks(2) {
        chain.push(matches_any(interp, local, pair[0], head_span)?);
        chain.push(pair[1]);
    }

    let otherwise = interp
        .forest
        .keyword("else", head_span)
        .map_err(|error| syntax(error, head_span))?;

    chain.push(otherwise);
    chain.push(default);

    let chain = list(interp, &chain, span)?;
    let let_ = symbol(interp, "let", head_span)?;

    let bindings = interp
        .forest
        .vector(&[local, *subject], span)
        .map_err(|error| syntax(error, span))?;

    list(interp, &[let_, bindings, chain], span)
}

fn comment(interp: &mut Interpreter, _: Datum, span: Span) -> Result<Datum> {
    nil(interp, span)
}

fn define(interp: &mut Interpreter, datum: Datum, span: Span, private: bool) -> Result<Datum> {
    let form_name = match private {
        true => "defn-",
        false => "defn",
    };

    let items = items(interp, datum);

    let [head, name, rest @ ..] = &items[..] else {
        return Err(form(form_name, "name, parameter vector and body"));
    };

    let Kind::Symbol(sym) = interp.forest.kind(*name) else {
        return Err(form(form_name, "symbol to name"));
    };

    let is = |item: &Datum, kind: fn(Kind) -> bool| kind(interp.forest.kind(*item));

    let doc = rest
        .first()
        .filter(|item| is(item, |kind| matches!(kind, Kind::Str(_))))
        .copied();

    let rest = &rest[usize::from(doc.is_some())..];

    let attrs = rest
        .first()
        .filter(|item| is(item, |kind| matches!(kind, Kind::Map(_))))
        .copied();

    let body = &rest[usize::from(attrs.is_some())..];

    if !body
        .first()
        .is_some_and(|item| is(item, |kind| matches!(kind, Kind::Vector(_))))
    {
        return Err(form(form_name, "parameter vector"));
    }

    let head_span = interp.forest.span(*head);
    let name_span = interp.forest.span(*name);

    let mut meta = Vec::with_capacity(2);

    if private {
        let keyword = interp
            .forest
            .keyword("private", name_span)
            .map_err(|error| syntax(error, name_span))?;

        meta.push(keyword);
    }

    meta.extend(attrs);

    let def_name = match meta.is_empty() {
        true => *name,
        false => interp
            .forest
            .with_meta(&meta, *name)
            .map_err(|error| syntax(error, name_span))?,
    };

    let full = interp.forest.name(sym).to_owned();

    let local = match full.split_once('/') {
        Some((ns, local)) if !ns.is_empty() && !local.is_empty() => local.to_owned(),
        _ => full.clone(),
    };

    let fn_head = symbol(interp, "fn", head_span)?;
    let fn_name = symbol(interp, &local, name_span)?;

    let mut lambda = Vec::with_capacity(body.len() + 2);
    lambda.push(fn_head);
    lambda.push(fn_name);
    lambda.extend_from_slice(body);

    let lambda = list(interp, &lambda, span)?;
    let def_head = symbol(interp, "def", head_span)?;

    let mut def = vec![def_head, def_name];
    def.extend(doc);
    def.push(lambda);

    list(interp, &def, span)
}

fn thread(interp: &mut Interpreter, datum: Datum, last: bool) -> Result<Datum> {
    let items = items(interp, datum);

    let [_, init, steps @ ..] = &items[..] else {
        let name = match last {
            true => "->>",
            false => "->",
        };

        return Err(form(name, "value to thread"));
    };

    let mut acc = *init;
    for &step in steps {
        let at = interp.forest.span(step);

        let parts = match interp.forest.kind(step) {
            Kind::List(parts) => interp.forest.items(parts).to_vec(),
            _ => Vec::new(),
        };

        let call = match (parts.split_first(), last) {
            (Some((&head, rest)), false) => [&[head, acc][..], rest].concat(),
            (Some(_), true) => [&parts[..], &[acc]].concat(),
            (None, _) => vec![step, acc],
        };

        acc = list(interp, &call, at)?;
    }

    Ok(acc)
}

fn conditional(
    interp: &mut Interpreter,
    datum: Datum,
    span: Span,
    name: &'static str,
    negate: bool,
) -> Result<Datum> {
    let items = items(interp, datum);

    let [head, test, body @ ..] = &items[..] else {
        return Err(form(name, "test and body"));
    };

    let head_span = interp.forest.span(*head);
    let do_ = symbol(interp, "do", head_span)?;
    let body = list(interp, &[&[do_][..], body].concat(), span)?;
    let if_ = symbol(interp, "if", head_span)?;

    let branches = match negate {
        false => vec![if_, *test, body],
        true => vec![if_, *test, nil(interp, span)?, body],
    };

    list(interp, &branches, span)
}

fn unmatched(interp: &mut Interpreter, span: Span) -> Result<Datum> {
    let assert = symbol(interp, "heka.core/assert", span)?;

    let no = interp
        .forest
        .boolean(false, span)
        .map_err(|error| syntax(error, span))?;

    let message = interp
        .forest
        .string("no clause of `case` matches", span)
        .map_err(|error| syntax(error, span))?;

    list(interp, &[assert, no, message], span)
}

fn matches_any(
    interp: &mut Interpreter,
    local: Datum,
    constant: Datum,
    span: Span,
) -> Result<Datum> {
    let alternatives = match interp.forest.kind(constant) {
        Kind::List(items) => interp.forest.items(items).to_vec(),
        _ => vec![constant],
    };

    let mut tests = Vec::with_capacity(alternatives.len() + 1);
    tests.push(symbol(interp, "heka.core/or", span)?);

    for alternative in alternatives {
        let at = interp.forest.span(alternative);

        let quoted = interp
            .forest
            .quoted(Quote::Plain, alternative, at)
            .map_err(|error| syntax(error, at))?;

        let equals = symbol(interp, "heka.core/=", span)?;

        tests.push(list(interp, &[equals, local, quoted], at)?);
    }

    match tests[..] {
        [_] => Err(form("case", "constants in each group")),
        [_, test] => Ok(test),
        _ => list(interp, &tests, span),
    }
}

fn items(interp: &Interpreter, datum: Datum) -> Vec<Datum> {
    match interp.forest.kind(datum) {
        Kind::List(items) => interp.forest.items(items).to_vec(),
        _ => Vec::new(),
    }
}

fn symbol(interp: &mut Interpreter, name: &str, span: Span) -> Result<Datum> {
    interp
        .forest
        .symbol(name, span)
        .map_err(|error| syntax(error, span))
}

fn list(interp: &mut Interpreter, items: &[Datum], span: Span) -> Result<Datum> {
    interp
        .forest
        .list(items, span)
        .map_err(|error| syntax(error, span))
}

fn nil(interp: &mut Interpreter, span: Span) -> Result<Datum> {
    interp.forest.nil(span).map_err(|error| syntax(error, span))
}

fn form(name: &'static str, expected: &'static str) -> Error {
    Fault::Form(name, expected).into()
}

fn syntax(error: SyntaxError, span: Span) -> Error {
    Error::from(Fault::Syntax(error)).at(span)
}
