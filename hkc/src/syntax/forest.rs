// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use core::fmt::{self, Write as _};
use std::collections::HashMap;
use std::sync::Arc;

use crate::source::Span;
use crate::syntax::SyntaxError;

/// Caps how deep forms nest in a forest;
/// the reader rejects deeper text.
pub const MAX_DEPTH: u16 = 256;

/// The format (`Cf`) and default-ignorable code points of
/// Unicode 15.1, as inclusive ranges: characters that show nothing.
const INVISIBLE: [(char, char); 25] = [
    ('\u{ad}', '\u{ad}'),
    ('\u{34f}', '\u{34f}'),
    ('\u{600}', '\u{605}'),
    ('\u{61c}', '\u{61c}'),
    ('\u{6dd}', '\u{6dd}'),
    ('\u{70f}', '\u{70f}'),
    ('\u{890}', '\u{891}'),
    ('\u{8e2}', '\u{8e2}'),
    ('\u{115f}', '\u{1160}'),
    ('\u{17b4}', '\u{17b5}'),
    ('\u{180b}', '\u{180f}'),
    ('\u{200b}', '\u{200f}'),
    ('\u{202a}', '\u{202e}'),
    ('\u{2060}', '\u{206f}'),
    ('\u{3164}', '\u{3164}'),
    ('\u{fe00}', '\u{fe0f}'),
    ('\u{feff}', '\u{feff}'),
    ('\u{ffa0}', '\u{ffa0}'),
    ('\u{fff0}', '\u{fffb}'),
    ('\u{110bd}', '\u{110bd}'),
    ('\u{110cd}', '\u{110cd}'),
    ('\u{13430}', '\u{1343f}'),
    ('\u{1bca0}', '\u{1bca3}'),
    ('\u{1d173}', '\u{1d17a}'),
    ('\u{e0000}', '\u{e0fff}'),
];

/// The marks, embeddings, overrides and isolates of the
/// bidirectional algorithm (UAX #9), which reorder shown text.
const BIDI_CONTROLS: [char; 12] = [
    '\u{61c}', '\u{200e}', '\u{200f}', '\u{202a}', '\u{202b}', '\u{202c}', '\u{202d}', '\u{202e}',
    '\u{2066}', '\u{2067}', '\u{2068}', '\u{2069}',
];

/// Refers to a datum of the [`Forest`] that built it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Datum(u32);

/// Refers to a name interned in a [`Forest`],
/// the name of a symbol or of a keyword.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Sym(u32);

/// Refers to the forms of a collection in a [`Forest`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Items {
    start: u32,
    len: u32,
}

/// Refers to the decoded contents of a string literal in a [`Forest`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Text {
    start: u32,
    len: u32,
}

/// Records the base an integer literal was written in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Radix {
    /// Base 10.
    Decimal,

    /// Base 16, written after `0x`.
    Hex,
}

/// Holds an integer literal: a sign, a 128-bit
/// magnitude and the radix it was written in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Int {
    negative: bool,
    magnitude: u128,
    radix: Radix,
}

impl Int {
    /// Builds an integer literal, dropping the sign of a zero.
    pub fn new(negative: bool, magnitude: u128, radix: Radix) -> Self {
        Self {
            negative: negative && magnitude != 0,
            magnitude,
            radix,
        }
    }

    /// Tells whether the literal is below zero.
    pub fn negative(self) -> bool {
        self.negative
    }

    /// Returns the absolute value of the literal.
    pub fn magnitude(self) -> u128 {
        self.magnitude
    }

    /// Returns the base the literal was written in.
    pub fn radix(self) -> Radix {
        self.radix
    }
}

/// Names the reader macros that wrap one form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quote {
    /// `'x`, which quotes `x`.
    Plain,

    /// `` `x ``, which quotes `x` as a template.
    Syntax,

    /// `~x`, which fills `x` into a template.
    Unquote,

    /// `~@x`, which splices the items of `x` into a template.
    Splice,
}

impl Quote {
    /// Returns the text that introduces the macro.
    pub fn prefix(self) -> &'static str {
        match self {
            Self::Plain => "'",
            Self::Syntax => "`",
            Self::Unquote => "~",
            Self::Splice => "~@",
        }
    }
}

/// Tells what a datum is, with the parts it holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `nil`.
    Nil,

    /// `true` or `false`.
    Bool(bool),

    /// An integer literal.
    Int(Int),

    /// A string literal.
    Str(Text),

    /// A symbol, such as `x` or `b3/compress`.
    Symbol(Sym),

    /// A keyword, named without its leading `:`.
    Keyword(Sym),

    /// `(...)`.
    List(Items),

    /// `[...]`.
    Vector(Items),

    /// `{...}`, keys and values alternating.
    Map(Items),

    /// `#{...}`.
    Set(Items),

    /// `#(...)`, a function literal.
    AnonFn(Items),

    /// A form wrapped by a reader macro.
    Quoted(Quote, Datum),
}

/// Stores the data of a compilation. It holds only data the reader
/// accepts, which makes printing and reading back give equal data.
#[derive(Debug, Default)]
pub struct Forest {
    nodes: Vec<Node>,
    items: Vec<Datum>,
    strings: String,
    names: Interner,
}

impl Forest {
    /// Returns what `datum` is.
    pub fn kind(&self, datum: Datum) -> Kind {
        self.node(datum).kind
    }

    /// Returns where `datum` came from in the source.
    pub fn span(&self, datum: Datum) -> Span {
        self.node(datum).span
    }

    /// Returns the metadata forms of `datum`, in source order.
    pub fn meta(&self, datum: Datum) -> &[Datum] {
        self.items(self.node(datum).meta)
    }

    /// Returns the forms of a collection.
    pub fn items(&self, items: Items) -> &[Datum] {
        let start = items.start as usize;

        &self.items[start..start + items.len as usize]
    }

    /// Returns the decoded contents of a string.
    pub fn text(&self, text: Text) -> &str {
        let start = text.start as usize;

        &self.strings[start..start + text.len as usize]
    }

    /// Returns the name of a symbol or a keyword.
    pub fn name(&self, sym: Sym) -> &str {
        self.names.name(sym)
    }

    /// Adds a `nil`.
    pub fn nil(&mut self, span: Span) -> Result<Datum, SyntaxError> {
        self.atom(Kind::Nil, span)
    }

    /// Adds `true` or `false`.
    pub fn boolean(&mut self, value: bool, span: Span) -> Result<Datum, SyntaxError> {
        self.atom(Kind::Bool(value), span)
    }

    /// Adds an integer literal.
    pub fn int(&mut self, int: Int, span: Span) -> Result<Datum, SyntaxError> {
        self.atom(Kind::Int(int), span)
    }

    /// Adds a string literal whose decoded contents are `text`.
    pub fn string(&mut self, text: &str, span: Span) -> Result<Datum, SyntaxError> {
        let full = SyntaxError::Full { span };
        let start = u32::try_from(self.strings.len()).map_err(|_| full)?;
        let len = u32::try_from(text.len()).map_err(|_| full)?;

        start.checked_add(len).ok_or(full)?;

        self.strings.push_str(text);

        self.atom(Kind::Str(Text { start, len }), span)
    }

    /// Adds the symbol `name`, refusing a name that reads back as something else.
    pub fn symbol(&mut self, name: &str, span: Span) -> Result<Datum, SyntaxError> {
        if !valid_name(name) || matches!(name, "nil" | "true" | "false") {
            return Err(SyntaxError::InvalidName { span });
        }

        let sym = self.names.intern(name).ok_or(SyntaxError::Full { span })?;

        self.atom(Kind::Symbol(sym), span)
    }

    /// Adds the keyword `:name`, refusing a name that reads back as something else.
    pub fn keyword(&mut self, name: &str, span: Span) -> Result<Datum, SyntaxError> {
        if !valid_name(name) {
            return Err(SyntaxError::InvalidName { span });
        }

        let sym = self.names.intern(name).ok_or(SyntaxError::Full { span })?;

        self.atom(Kind::Keyword(sym), span)
    }

    /// Adds a list of `items`.
    pub fn list(&mut self, items: &[Datum], span: Span) -> Result<Datum, SyntaxError> {
        self.collection(Kind::List, items, span, false)
    }

    /// Adds a vector of `items`.
    pub fn vector(&mut self, items: &[Datum], span: Span) -> Result<Datum, SyntaxError> {
        self.collection(Kind::Vector, items, span, false)
    }

    /// Adds a map whose `items` alternate keys and values.
    pub fn map(&mut self, items: &[Datum], span: Span) -> Result<Datum, SyntaxError> {
        match items.last() {
            Some(&key) if !items.len().is_multiple_of(2) => Err(SyntaxError::OddMap {
                key: self.span(key),
            }),
            _ => self.collection(Kind::Map, items, span, false),
        }
    }

    /// Adds a set of `items`.
    pub fn set(&mut self, items: &[Datum], span: Span) -> Result<Datum, SyntaxError> {
        self.collection(Kind::Set, items, span, false)
    }

    /// Adds a `#(...)` function literal of `items`, refusing one inside another.
    pub fn anon_fn(&mut self, items: &[Datum], span: Span) -> Result<Datum, SyntaxError> {
        match items.iter().find(|&&item| self.node(item).anon) {
            Some(&inner) => Err(SyntaxError::NestedAnonFn {
                span: self.span(inner),
            }),
            None => self.collection(Kind::AnonFn, items, span, true),
        }
    }

    /// Adds `inner` wrapped by the reader macro `quote`.
    pub fn quoted(&mut self, quote: Quote, inner: Datum, span: Span) -> Result<Datum, SyntaxError> {
        let node = self.node(inner);

        self.push(Node {
            kind: Kind::Quoted(quote, inner),
            span,
            meta: Items::default(),
            depth: deeper(node.depth, span)?,
            anon: node.anon,
        })
    }

    /// Adds a copy of `target` whose metadata is `meta`
    /// followed by its own, as `^m1 ^m2 x` stacks them.
    pub fn with_meta(&mut self, meta: &[Datum], target: Datum) -> Result<Datum, SyntaxError> {
        let node = self.node(target);

        let mut depth = node.depth;
        let mut anon = node.anon;

        for &form in meta {
            let inner = self.node(form);

            match inner.kind {
                Kind::Keyword(_)
                | Kind::Symbol(_)
                | Kind::Str(_)
                | Kind::Map(_)
                | Kind::Vector(_)
                | Kind::List(_) => {
                    depth = depth.max(deeper(inner.depth, node.span)?);
                    anon |= inner.anon;
                }
                _ => return Err(SyntaxError::MetaForm { span: inner.span }),
            }
        }

        match node.kind {
            Kind::Symbol(_)
            | Kind::List(_)
            | Kind::Vector(_)
            | Kind::Map(_)
            | Kind::Set(_)
            | Kind::AnonFn(_) => {}
            _ => return Err(SyntaxError::MetaTarget { span: node.span }),
        }

        let full = SyntaxError::Full { span: node.span };
        let start = u32::try_from(self.items.len()).map_err(|_| full)?;
        let len = meta
            .len()
            .checked_add(node.meta.len as usize)
            .and_then(|len| u32::try_from(len).ok())
            .ok_or(full)?;

        start.checked_add(len).ok_or(full)?;

        let existing = node.meta.start as usize;

        self.items.extend_from_slice(meta);
        self.items
            .extend_from_within(existing..existing + node.meta.len as usize);

        self.push(Node {
            meta: Items { start, len },
            depth,
            anon,
            ..node
        })
    }

    /// Compares two data by content and metadata,
    /// ignoring spans and integer radix.
    pub fn equal(&self, a: Datum, b: Datum) -> bool {
        let (x, y) = (self.node(a), self.node(b));
        let same = match (x.kind, y.kind) {
            (Kind::Nil, Kind::Nil) => true,
            (Kind::Bool(p), Kind::Bool(q)) => p == q,
            (Kind::Int(p), Kind::Int(q)) => p.negative == q.negative && p.magnitude == q.magnitude,
            (Kind::Str(p), Kind::Str(q)) => self.text(p) == self.text(q),
            (Kind::Symbol(p), Kind::Symbol(q)) | (Kind::Keyword(p), Kind::Keyword(q)) => p == q,
            (Kind::List(p), Kind::List(q))
            | (Kind::Vector(p), Kind::Vector(q))
            | (Kind::Map(p), Kind::Map(q))
            | (Kind::Set(p), Kind::Set(q))
            | (Kind::AnonFn(p), Kind::AnonFn(q)) => self.equal_items(p, q),
            (Kind::Quoted(p, i), Kind::Quoted(q, j)) => p == q && self.equal(i, j),
            _ => false,
        };

        same && self.equal_items(x.meta, y.meta)
    }

    /// Prints `datum` as text that the reader reads back unchanged.
    pub fn display(&self, datum: Datum) -> Printed<'_> {
        Printed {
            forest: self,
            datum,
        }
    }

    /// Interns `name` for a symbol or a keyword that the evaluator builds.
    pub(crate) fn intern(&mut self, name: &str) -> Option<Sym> {
        self.names.intern(name)
    }

    /// Returns the number of datums the forest holds.
    pub(crate) fn size(&self) -> usize {
        self.nodes.len()
    }

    /// Returns the number of item slots the forest's collections hold.
    pub(crate) fn slots(&self) -> usize {
        self.items.len()
    }

    fn node(&self, datum: Datum) -> Node {
        self.nodes[datum.0 as usize]
    }

    fn atom(&mut self, kind: Kind, span: Span) -> Result<Datum, SyntaxError> {
        self.push(Node {
            kind,
            span,
            meta: Items::default(),
            depth: 0,
            anon: false,
        })
    }

    fn push(&mut self, node: Node) -> Result<Datum, SyntaxError> {
        let index =
            u32::try_from(self.nodes.len()).map_err(|_| SyntaxError::Full { span: node.span })?;

        self.nodes.push(node);

        Ok(Datum(index))
    }

    fn collection(
        &mut self,
        make: fn(Items) -> Kind,
        items: &[Datum],
        span: Span,
        anon_fn: bool,
    ) -> Result<Datum, SyntaxError> {
        let mut deepest = 0;
        let mut anon = anon_fn;

        for &item in items {
            let node = self.node(item);

            deepest = deepest.max(node.depth);
            anon |= node.anon;
        }

        let depth = deeper(deepest, span)?;
        let full = SyntaxError::Full { span };

        let start = u32::try_from(self.items.len()).map_err(|_| full)?;
        let len = u32::try_from(items.len()).map_err(|_| full)?;

        start.checked_add(len).ok_or(full)?;

        self.items.extend_from_slice(items);

        self.push(Node {
            kind: make(Items { start, len }),
            span,
            meta: Items::default(),
            depth,
            anon,
        })
    }

    fn equal_items(&self, a: Items, b: Items) -> bool {
        let (a, b) = (self.items(a), self.items(b));

        a.len() == b.len() && a.iter().zip(b).all(|(&p, &q)| self.equal(p, q))
    }

    fn write(&self, datum: Datum, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let node = self.node(datum);

        for &meta in self.items(node.meta) {
            f.write_char('^')?;
            self.write(meta, f)?;
            f.write_char(' ')?;
        }

        match node.kind {
            Kind::Nil => f.write_str("nil"),
            Kind::Bool(value) => write!(f, "{value}"),
            Kind::Int(int) => {
                let sign = if int.negative { "-" } else { "" };

                match int.radix {
                    Radix::Decimal => write!(f, "{sign}{}", int.magnitude),
                    Radix::Hex => write!(f, "{sign}0x{:x}", int.magnitude),
                }
            }
            Kind::Str(text) => write_string(self.text(text), f),
            Kind::Symbol(sym) => f.write_str(self.name(sym)),
            Kind::Keyword(sym) => write!(f, ":{}", self.name(sym)),
            Kind::List(items) => self.write_items("(", items, ")", f),
            Kind::Vector(items) => self.write_items("[", items, "]", f),
            Kind::Map(items) => self.write_items("{", items, "}", f),
            Kind::Set(items) => self.write_items("#{", items, "}", f),
            Kind::AnonFn(items) => self.write_items("#(", items, ")", f),
            Kind::Quoted(quote, inner) => {
                f.write_str(quote.prefix())?;
                self.write(inner, f)
            }
        }
    }

    fn write_items(
        &self,
        open: &str,
        items: Items,
        close: &str,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str(open)?;

        for (index, &item) in self.items(items).iter().enumerate() {
            if index > 0 {
                f.write_char(' ')?;
            }

            self.write(item, f)?;
        }

        f.write_str(close)
    }
}

/// Prints a datum through `Display`.
pub struct Printed<'a> {
    forest: &'a Forest,
    datum: Datum,
}

impl fmt::Display for Printed<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.forest.write(self.datum, f)
    }
}

#[derive(Clone, Copy, Debug)]
struct Node {
    kind: Kind,
    span: Span,
    meta: Items,
    depth: u16,
    anon: bool,
}

#[derive(Debug, Default)]
struct Interner {
    ids: HashMap<Arc<str>, Sym>,
    names: Vec<Arc<str>>,
}

impl Interner {
    fn intern(&mut self, name: &str) -> Option<Sym> {
        match self.ids.get(name) {
            Some(&sym) => Some(sym),
            None => {
                let sym = Sym(u32::try_from(self.names.len()).ok()?);
                let name: Arc<str> = Arc::from(name);

                self.names.push(Arc::clone(&name));
                self.ids.insert(name, sym);

                Some(sym)
            }
        }
    }

    fn name(&self, sym: Sym) -> &str {
        &self.names[sym.0 as usize]
    }
}

/// Tells whether `c` ends a token.
pub(crate) fn is_terminator(c: char) -> bool {
    c.is_whitespace()
        || matches!(
            c,
            ',' | '(' | ')' | '[' | ']' | '{' | '}' | '"' | ';' | '@' | '^' | '`' | '~' | '\\'
        )
}

/// Tells whether a token starting with `first` and `second` reads as a number.
pub(crate) fn looks_numeric(first: char, second: Option<char>) -> bool {
    first.is_ascii_digit()
        || (matches!(first, '+' | '-') && second.is_some_and(|c| c.is_ascii_digit()))
}

/// Tells whether `name` reads back as itself, as a symbol or after a `:`.
pub(crate) fn valid_name(name: &str) -> bool {
    let mut chars = name.chars();

    let shaped = match (chars.next(), chars.next()) {
        (None, _) | (Some(':' | '#' | '\''), _) => false,
        (Some(first), second) => !looks_numeric(first, second),
    };

    let slashes = name.matches('/').count();
    let namespaced = name == "/"
        || slashes == 0
        || (slashes == 1 && !name.starts_with('/') && !name.ends_with('/'));

    shaped
        && namespaced
        && !name.ends_with(':')
        && !name
            .chars()
            .any(|c| is_terminator(c) || c.is_control() || is_invisible(c))
}

/// Tells whether `c` shows nothing:
/// a format or default-ignorable code point.
pub(crate) fn is_invisible(c: char) -> bool {
    !c.is_ascii()
        && INVISIBLE
            .iter()
            .any(|&(low, high)| (low..=high).contains(&c))
}

/// Tells whether `c` reorders how the surrounding text shows.
pub(crate) fn is_bidi_control(c: char) -> bool {
    BIDI_CONTROLS.contains(&c)
}

fn deeper(depth: u16, span: Span) -> Result<u16, SyntaxError> {
    if depth < MAX_DEPTH {
        Ok(depth + 1)
    } else {
        Err(SyntaxError::TooDeep { span })
    }
}

fn write_string(text: &str, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_char('"')?;

    for c in text.chars() {
        match c {
            '"' => f.write_str("\\\"")?,
            '\\' => f.write_str("\\\\")?,
            '\n' => f.write_str("\\n")?,
            '\t' => f.write_str("\\t")?,
            '\r' => f.write_str("\\r")?,
            '\0' => f.write_str("\\0")?,
            c if c.is_control() || is_invisible(c) => write!(f, "\\u{{{:x}}}", u32::from(c))?,
            c => f.write_char(c)?,
        }
    }

    f.write_char('"')
}
