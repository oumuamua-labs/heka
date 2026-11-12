// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use core::fmt::Display;
use core::iter;

use crate::diag::Diagnostic;
use crate::source::{FileId, SourceMap, Span};
use crate::syntax::forest::{Datum, Forest, Kind};
use crate::syntax::reader::read;

/// Lists the heads whose bodies indent two columns past
/// the paren. Every symbol that starts with `def` joins them.
const BODY_FORMS: [&str; 13] = [
    "ns", "fn", "let", "loop", "if", "if-not", "when", "when-not", "cond", "case", "do", "for",
    "comment",
];

struct Printer<'f, 's> {
    forest: &'f Forest,
    text: &'s str,
    pos: usize,
    out: String,
    column: usize,
    comments: Vec<&'s str>,
}

impl<'s> Printer<'_, 's> {
    fn file(&mut self, forms: &[Datum]) -> Result<(), Desync> {
        let mut prev = Prev::Start;

        for &form in forms {
            self.gap(prev, self.next(form), 0)?;
            self.item(form)?;

            prev = Prev::Form;
        }

        self.gap(prev, Next::End, 0)?;

        Ok(())
    }

    fn item(&mut self, datum: Datum) -> Result<(), Desync> {
        let forest = self.forest;
        let start = self.column;
        let span = forest.span(datum);
        let meta = forest.meta(datum);

        for (index, &form) in meta.iter().enumerate() {
            self.push("^");

            self.pos += 1;

            self.gap(Prev::Prefix, self.next(form), start)?;
            self.item(form)?;

            let next = if index + 1 < meta.len() {
                Next::Caret
            } else {
                Next::Form(span.start as usize)
            };

            self.gap(Prev::Form, next, start)?;
        }

        match forest.kind(datum) {
            Kind::List(items) => self.collection(span, "(", forest.items(items), true),
            Kind::AnonFn(items) => self.collection(span, "#(", forest.items(items), true),
            Kind::Vector(items) => self.collection(span, "[", forest.items(items), false),
            Kind::Map(items) => self.collection(span, "{", forest.items(items), false),
            Kind::Set(items) => self.collection(span, "#{", forest.items(items), false),
            Kind::Quoted(quote, inner) => {
                self.push(quote.prefix());

                self.pos = span.start as usize + quote.prefix().len();

                self.gap(Prev::Prefix, self.next(inner), start)?;
                self.item(inner)
            }
            Kind::Nil
            | Kind::Bool(_)
            | Kind::Int(_)
            | Kind::Str(_)
            | Kind::Symbol(_)
            | Kind::Keyword(_) => {
                let text = self.text;
                self.push(&text[span.start as usize..span.end as usize]);

                self.pos = span.end as usize;

                Ok(())
            }
        }
    }

    fn collection(
        &mut self,
        span: Span,
        open: &'static str,
        items: &[Datum],
        headed: bool,
    ) -> Result<(), Desync> {
        let text = self.text;
        let close = span.end as usize - 1;
        let inner = self.column + open.len();

        self.push(open);

        self.pos = span.start as usize + open.len();

        let rule = match items.first() {
            Some(&head) if headed => self.rule(head),
            _ => Rule::Align,
        };

        let mut prev = Prev::Open;
        let mut indent = inner;

        for (index, &item) in items.iter().enumerate() {
            let broke = self.gap(prev, self.next(item), indent)?;

            if index == 1 && rule == Rule::Call && !broke {
                indent = self.column;
            }

            self.item(item)?;

            if index == 0 && rule == Rule::Body {
                indent = inner + 1;
            }

            prev = Prev::Form;
        }

        self.gap(prev, Next::Close(close), indent)?;
        self.push(&text[close..close + 1]);

        self.pos = close + 1;

        Ok(())
    }

    fn gap(&mut self, prev: Prev, next: Next, indent: usize) -> Result<bool, Desync> {
        let text = self.text;
        let start = self.pos;

        let mut scan = Trivia {
            rest: &text[start..],
        };

        let mut comma = false;
        for piece in scan.by_ref() {
            comma |= piece == Piece::Comma;
        }

        let end = text.len() - scan.rest.len();
        let found = match next {
            Next::Form(at) | Next::Close(at) => end == at,
            Next::Caret => text[end..].starts_with('^'),
            Next::End => end == text.len(),
        };

        if !found {
            return Err(Desync { at: end });
        }

        if comma && prev == Prev::Form {
            self.push(",");
        }

        let mut first = true;
        let mut broke = false;
        let mut newlines = 0;
        let mut spaces = 0;

        for piece in (Trivia {
            rest: &text[start..end],
        }) {
            match piece {
                Piece::Space => spaces += 1,
                Piece::Comma => {}
                Piece::Newline => {
                    newlines += 1;
                    spaces = 0;
                }
                Piece::Comment(comment) => {
                    let comment = comment.trim_end();

                    if newlines == 0 && prev != Prev::Start {
                        self.spaces(spaces.max(1));
                    } else {
                        let most = match (first, prev) {
                            (true, Prev::Start) => 0,
                            (true, Prev::Open | Prev::Prefix) => 1,
                            _ => 2,
                        };

                        broke |= self.lines(newlines.min(most), indent);
                    }

                    self.push(comment);
                    self.comments.push(comment);

                    first = false;
                    newlines = 0;
                    spaces = 0;
                }
            }
        }

        match next {
            Next::End if self.out.is_empty() => {}
            Next::End => self.out.push('\n'),
            Next::Close(_) if first => {}
            Next::Close(_) => broke |= self.lines(1, indent),
            Next::Form(_) | Next::Caret if first && (newlines == 0 || prev != Prev::Form) => {
                if prev == Prev::Form {
                    self.spaces(spaces.max(1));
                }
            }
            Next::Form(_) | Next::Caret => broke |= self.lines(newlines.min(2), indent),
        }

        self.pos = end;

        Ok(broke)
    }

    fn rule(&self, head: Datum) -> Rule {
        match self.forest.kind(head) {
            Kind::Symbol(sym) => {
                let name = self.forest.name(sym);
                let name = name.rsplit_once('/').map_or(name, |(_, name)| name);

                if name.starts_with("def") || BODY_FORMS.contains(&name) {
                    Rule::Body
                } else {
                    Rule::Call
                }
            }
            Kind::Keyword(_) => Rule::Call,
            _ => Rule::Align,
        }
    }

    fn next(&self, datum: Datum) -> Next {
        if self.forest.meta(datum).is_empty() {
            Next::Form(self.forest.span(datum).start as usize)
        } else {
            Next::Caret
        }
    }

    fn push(&mut self, text: &str) {
        self.out.push_str(text);

        self.column = match text.rfind('\n') {
            Some(at) => text[at + 1..].chars().count(),
            None => self.column + text.chars().count(),
        };
    }

    fn spaces(&mut self, count: usize) {
        self.out.extend(iter::repeat_n(' ', count));

        self.column += count;
    }

    fn lines(&mut self, count: usize, indent: usize) -> bool {
        if count == 0 {
            return false;
        }

        self.column = 0;

        self.out.extend(iter::repeat_n('\n', count));
        self.spaces(indent);

        true
    }
}

/// Names what a gap between two tokens follows.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Prev {
    /// The start of the file.
    Start,

    /// An opening delimiter.
    Open,

    /// A quote prefix or a `^`.
    Prefix,

    /// A form.
    Form,
}

/// Names what a gap leads to, with the byte it starts at.
#[derive(Clone, Copy)]
enum Next {
    /// The start of a form, past any metadata.
    Form(usize),

    /// The `^` that opens the metadata of a form.
    Caret,

    /// A closing delimiter.
    Close(usize),

    /// The end of the file.
    End,
}

/// Decides where a new line inside a collection starts.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Rule {
    /// Two columns past the opening paren.
    Body,

    /// Under the first argument when it shares the line
    /// of the head, and under the head otherwise.
    Call,

    /// Under the first item.
    Align,
}

/// Holds one piece of the trivia between two tokens.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Piece<'s> {
    /// A space, a tab or another blank character.
    Space,

    /// A line break.
    Newline,

    /// A comma.
    Comma,

    /// A comment, from its `;` to the end of its line.
    Comment(&'s str),
}

struct Trivia<'s> {
    rest: &'s str,
}

impl<'s> Iterator for Trivia<'s> {
    type Item = Piece<'s>;

    fn next(&mut self) -> Option<Piece<'s>> {
        let rest = self.rest;

        let (piece, len) = match rest.chars().next()? {
            '\n' => (Piece::Newline, 1),
            ',' => (Piece::Comma, 1),
            ';' => {
                let len = rest.find('\n').unwrap_or(rest.len());

                (Piece::Comment(&rest[..len]), len)
            }
            c if c.is_whitespace() => (Piece::Space, c.len_utf8()),
            _ => return None,
        };

        self.rest = &rest[len..];

        Some(piece)
    }
}

struct Layout<'s> {
    forms: Vec<Datum>,
    text: String,
    comments: Vec<&'s str>,
}

struct Desync {
    at: usize,
}

/// Formats `file` in the canonical layout and returns
/// the new text. The text reads back as the same data
/// and comments, and formatting it again changes nothing.
pub fn format(sources: &SourceMap, file: FileId) -> Result<String, Diagnostic> {
    let name = sources.name(file);

    let mut forest = Forest::default();
    let first = layout(&mut forest, sources, file)?;

    let mut output = SourceMap::default();
    let copy = output.load(name, first.text.into_bytes())?;

    let second = layout(&mut forest, &output, copy).map_err(|error| {
        bug(
            name,
            format_args!("the formatted text does not read back: {}", error.message),
        )
    })?;

    let same = first.forms.len() == second.forms.len()
        && first
            .forms
            .iter()
            .zip(&second.forms)
            .all(|(&a, &b)| forest.equal(a, b));

    if !same {
        return Err(bug(name, "the formatted text reads as other data"));
    }

    if first.comments != second.comments {
        return Err(bug(name, "the formatted text changes a comment"));
    }

    if second.text != output.text(copy) {
        return Err(bug(name, "formatting the formatted text changes it"));
    }

    Ok(second.text)
}

fn layout<'s>(
    forest: &mut Forest,
    sources: &'s SourceMap,
    file: FileId,
) -> Result<Layout<'s>, Diagnostic> {
    let forms = read(forest, sources, file)?;
    let text = sources.text(file);

    let mut printer = Printer {
        forest,
        text,
        pos: 0,
        out: String::with_capacity(text.len()),
        column: 0,
        comments: Vec::new(),
    };

    printer.file(&forms).map_err(|Desync { at }| {
        let at = sources.location(file, at as u32);

        bug(
            sources.name(file),
            format_args!("the layout lost its place at {}:{}", at.line, at.column),
        )
    })?;

    Ok(Layout {
        forms,
        text: printer.out,
        comments: printer.comments,
    })
}

fn bug(name: &str, what: impl Display) -> Diagnostic {
    Diagnostic::error(None, format!("{name}: formatter bug: {what}"))
}
