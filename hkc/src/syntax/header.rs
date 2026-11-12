// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::diag::Diagnostic;
use crate::source::Span;
use crate::syntax::forest::{Datum, Forest, Kind, Sym};

/// Names the prelude's namespace, which no file declares.
pub(crate) const CORE: &str = "heka.core";

/// The namespace and the requires of an `ns` form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Header {
    pub(crate) name: Sym,
    pub(crate) name_span: Span,
    pub(crate) requires: Vec<Require>,
}

/// A namespace a file requires, and its alias.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Require {
    pub(crate) namespace: Sym,
    pub(crate) alias: Option<Sym>,
    pub(crate) span: Span,
}

/// Why an `ns` form is malformed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HeaderError {
    /// An `ns` with no namespace name.
    Missing { span: Span },

    /// A namespace or an alias that breaks the naming rule.
    Name { span: Span },

    /// A file that declares the prelude's namespace.
    Reserved { span: Span },

    /// A clause other than `(:require ...)`.
    Clause { span: Span },

    /// A require other than `ns`, `[ns]` and `[ns :as alias]`.
    Spec { span: Span },
}

impl From<HeaderError> for Diagnostic {
    fn from(error: HeaderError) -> Self {
        let (span, message) = match error {
            HeaderError::Missing { span } => (span, "`ns` expects a namespace name"),
            HeaderError::Name { span } => (
                span,
                "namespace and alias names are dot-separated segments \
                 of ASCII letters, digits, `-` and `_`",
            ),
            HeaderError::Reserved { span } => (
                span,
                "`heka.core` is the prelude's namespace: a file cannot declare it",
            ),
            HeaderError::Clause { span } => {
                (span, "`ns` expects `(:require ...)` clauses after its name")
            }
            HeaderError::Spec { span } => (
                span,
                "`:require` takes a namespace, `[namespace]` or `[namespace :as alias]`",
            ),
        };

        Diagnostic::error(Some(span), message)
    }
}

/// Parses `datum` as an `ns` form, or returns `None` for any other form.
pub(crate) fn header(forest: &Forest, datum: Datum) -> Result<Option<Header>, HeaderError> {
    let Kind::List(items) = forest.kind(datum) else {
        return Ok(None);
    };

    let (name, clauses) = match forest.items(items) {
        [head, rest @ ..] if symbol(forest, *head, "ns") => match rest {
            [name, clauses @ ..] => (*name, clauses),
            [] => {
                return Err(HeaderError::Missing {
                    span: forest.span(datum),
                });
            }
        },
        _ => return Ok(None),
    };

    let name_span = forest.span(name);
    let name = namespace(forest, name)?;

    if forest.name(name) == CORE {
        return Err(HeaderError::Reserved { span: name_span });
    }

    let mut requires = Vec::new();
    for &clause in clauses {
        for &spec in specs(forest, clause)? {
            requires.push(require(forest, spec)?);
        }
    }

    Ok(Some(Header {
        name,
        name_span,
        requires,
    }))
}

fn specs(forest: &Forest, clause: Datum) -> Result<&[Datum], HeaderError> {
    if let Kind::List(items) = forest.kind(clause)
        && let [head, specs @ ..] = forest.items(items)
        && keyword(forest, *head, "require")
    {
        return Ok(specs);
    }

    Err(HeaderError::Clause {
        span: forest.span(clause),
    })
}

fn require(forest: &Forest, spec: Datum) -> Result<Require, HeaderError> {
    let span = forest.span(spec);

    let (namespace_form, alias_form) = match forest.kind(spec) {
        Kind::Symbol(_) => (spec, None),
        Kind::Vector(items) => match *forest.items(items) {
            [namespace] => (namespace, None),
            [namespace, marker, alias] if keyword(forest, marker, "as") => (namespace, Some(alias)),
            _ => return Err(HeaderError::Spec { span }),
        },
        _ => return Err(HeaderError::Spec { span }),
    };

    let alias = match alias_form {
        Some(alias) => Some(namespace(forest, alias)?),
        None => None,
    };

    Ok(Require {
        namespace: namespace(forest, namespace_form)?,
        alias,
        span,
    })
}

fn namespace(forest: &Forest, datum: Datum) -> Result<Sym, HeaderError> {
    match forest.kind(datum) {
        Kind::Symbol(sym) if portable(forest.name(sym)) => Ok(sym),
        _ => Err(HeaderError::Name {
            span: forest.span(datum),
        }),
    }
}

/// Tells whether `name` maps to a module path and stays valid inside a bus id.
fn portable(name: &str) -> bool {
    name.split('.').all(|segment| {
        !segment.is_empty()
            && segment
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_'))
    })
}

fn symbol(forest: &Forest, datum: Datum, name: &str) -> bool {
    matches!(forest.kind(datum), Kind::Symbol(sym) if forest.name(sym) == name)
}

fn keyword(forest: &Forest, datum: Datum, name: &str) -> bool {
    matches!(forest.kind(datum), Kind::Keyword(sym) if forest.name(sym) == name)
}
