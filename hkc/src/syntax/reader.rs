// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::source::{FileId, SourceMap, Span};
use crate::syntax::SyntaxError;
use crate::syntax::forest::{
    Datum, Forest, Int, MAX_DEPTH, Quote, Radix, is_bidi_control, is_invisible, is_terminator,
    looks_numeric,
};

struct Reader<'a> {
    forest: &'a mut Forest,
    text: &'a str,
    file: FileId,
    pos: usize,
    items: Vec<Datum>,
    buffer: String,
    in_anon_fn: bool,
}

impl<'a> Reader<'a> {
    fn new(forest: &'a mut Forest, sources: &'a SourceMap, file: FileId) -> Self {
        Self {
            forest,
            text: sources.text(file),
            file,
            pos: 0,
            items: Vec::new(),
            buffer: String::new(),
            in_anon_fn: false,
        }
    }

    fn top(&mut self) -> Result<Option<Datum>, SyntaxError> {
        self.skip_trivia()?;

        match self.peek() {
            None => Ok(None),
            Some(found @ (')' | ']' | '}')) => Err(SyntaxError::UnexpectedClose {
                span: self.span(self.pos, self.pos + 1),
                found,
            }),
            Some(first) => self.form(0, first).map(Some),
        }
    }

    fn form(&mut self, level: u16, first: char) -> Result<Datum, SyntaxError> {
        if first != '^' {
            return self.datum(level, first);
        }

        let base = self.items.len();

        let mut next = first;
        while next == '^' {
            let at = self.pos;
            let marker = self.span(at, at + 1);

            self.enter(level, at)?;

            self.pos += 1;

            let meta_first = self.next_form(marker, "`^`")?;
            let meta = self.form(level + 1, meta_first)?;

            self.items.push(meta);

            next = self.next_form(marker, "its metadata")?;
        }

        let target = self.datum(level, next)?;
        let datum = self.forest.with_meta(&self.items[base..], target);

        self.items.truncate(base);

        datum
    }

    fn datum(&mut self, level: u16, first: char) -> Result<Datum, SyntaxError> {
        let start = self.pos;

        match first {
            '(' => self.collection(level, start, "(", ')', Shape::List),
            '[' => self.collection(level, start, "[", ']', Shape::Vector),
            '{' => self.collection(level, start, "{", '}', Shape::Map),
            '"' => self.string(start),
            '\'' => self.quoted(level, start, Quote::Plain),
            '`' => self.quoted(level, start, Quote::Syntax),
            '~' if self.peek_second() == Some('@') => self.quoted(level, start, Quote::Splice),
            '~' => self.quoted(level, start, Quote::Unquote),
            '#' => self.dispatch(level, start),
            '@' => Err(SyntaxError::Unsupported {
                span: self.span(start, start + 1),
                what: "deref `@`",
            }),
            '\\' => Err(SyntaxError::Unsupported {
                span: self.span(start, start + 1),
                what: "a character literal",
            }),
            _ => self.token(start),
        }
    }

    fn collection(
        &mut self,
        level: u16,
        start: usize,
        delimiter: &'static str,
        expected: char,
        shape: Shape,
    ) -> Result<Datum, SyntaxError> {
        self.enter(level, start)?;

        self.pos = start + delimiter.len();

        let open = self.span(start, self.pos);
        let base = self.items.len();

        loop {
            self.skip_trivia()?;

            match self.peek() {
                None => {
                    return Err(SyntaxError::Unclosed {
                        open,
                        delimiter,
                        expected,
                    });
                }
                Some(c) if c == expected => break,
                Some(found @ (')' | ']' | '}')) => {
                    return Err(SyntaxError::MismatchedClose {
                        open,
                        delimiter,
                        close: self.span(self.pos, self.pos + 1),
                        expected,
                        found,
                    });
                }
                Some(c) => {
                    let item = self.form(level + 1, c)?;
                    self.items.push(item);
                }
            }
        }

        self.pos += 1;

        let span = self.span(start, self.pos);
        let items = &self.items[base..];

        let datum = match shape {
            Shape::List => self.forest.list(items, span),
            Shape::Vector => self.forest.vector(items, span),
            Shape::Map => self.forest.map(items, span),
            Shape::Set => self.forest.set(items, span),
            Shape::AnonFn => self.forest.anon_fn(items, span),
        };

        self.items.truncate(base);

        datum
    }

    fn quoted(&mut self, level: u16, start: usize, quote: Quote) -> Result<Datum, SyntaxError> {
        self.enter(level, start)?;

        self.pos = start + quote.prefix().len();

        let marker = self.span(start, self.pos);
        let first = self.next_form(marker, after(quote))?;
        let inner = self.form(level + 1, first)?;
        let span = self.span(start, self.pos);

        self.forest.quoted(quote, inner, span)
    }

    fn dispatch(&mut self, level: u16, start: usize) -> Result<Datum, SyntaxError> {
        match self.peek_second() {
            Some('(') if self.in_anon_fn => Err(SyntaxError::NestedAnonFn {
                span: self.span(start, start + 2),
            }),
            Some('(') => {
                self.in_anon_fn = true;

                let datum = self.collection(level, start, "#(", ')', Shape::AnonFn);

                self.in_anon_fn = false;

                datum
            }
            Some('{') => self.collection(level, start, "#{", '}', Shape::Set),
            Some('_') => Err(SyntaxError::Unsupported {
                span: self.span(start, start + 2),
                what: "discard `#_`",
            }),
            second => Err(SyntaxError::InvalidDispatch {
                span: self.span(start, start + 1 + second.map_or(0, char::len_utf8)),
            }),
        }
    }

    fn string(&mut self, start: usize) -> Result<Datum, SyntaxError> {
        let text = self.text;
        let open = self.span(start, start + 1);

        self.pos = start + 1;
        self.buffer.clear();

        loop {
            let rest = &text[self.pos..];
            let run = rest.find(['"', '\\']).unwrap_or(rest.len());

            self.reject_bidi(&rest[..run], self.pos)?;
            self.buffer.push_str(&rest[..run]);

            self.pos += run;

            match self.peek() {
                None => return Err(SyntaxError::UnterminatedString { open }),
                Some('"') => break,
                Some(_) => {
                    let decoded = self.escape(open)?;
                    self.buffer.push(decoded);
                }
            }
        }

        self.pos += 1;

        let span = self.span(start, self.pos);

        self.forest.string(&self.buffer, span)
    }

    fn escape(&mut self, open: Span) -> Result<char, SyntaxError> {
        let start = self.pos;

        self.pos += 1;

        let decoded = match self.peek() {
            None => return Err(SyntaxError::UnterminatedString { open }),
            Some('u') => return self.unicode_escape(start),
            Some('n') => '\n',
            Some('t') => '\t',
            Some('r') => '\r',
            Some('0') => '\0',
            Some('\\') => '\\',
            Some('"') => '"',
            Some(other) => {
                return Err(SyntaxError::InvalidEscape {
                    span: self.span(start, self.pos + other.len_utf8()),
                });
            }
        };

        self.pos += 1;

        Ok(decoded)
    }

    fn unicode_escape(&mut self, start: usize) -> Result<char, SyntaxError> {
        let text = self.text;
        let digits = text[self.pos + 1..]
            .strip_prefix('{')
            .and_then(|rest| rest.split_once('}'))
            .map(|(digits, _)| digits);

        let decoded = digits
            .filter(|digits| {
                (1..=6).contains(&digits.len()) && digits.chars().all(|c| c.is_ascii_hexdigit())
            })
            .and_then(|digits| u32::from_str_radix(digits, 16).ok())
            .and_then(char::from_u32);

        match (digits, decoded) {
            (Some(digits), Some(c)) => {
                self.pos += "u{".len() + digits.len() + "}".len();

                Ok(c)
            }
            (Some(digits), None) => Err(SyntaxError::InvalidEscape {
                span: self.span(start, self.pos + "u{".len() + digits.len() + "}".len()),
            }),
            (None, _) => Err(SyntaxError::InvalidEscape {
                span: self.span(start, self.pos + 1),
            }),
        }
    }

    fn token(&mut self, start: usize) -> Result<Datum, SyntaxError> {
        let text = self.text;
        let rest = &text[start..];
        let token = &rest[..rest.find(is_terminator).unwrap_or(rest.len())];

        self.pos = start + token.len();

        let span = self.span(start, self.pos);

        if let Some((at, found)) = token.char_indices().find(|&(_, c)| is_invisible(c)) {
            return Err(SyntaxError::Invisible {
                span: self.span(start + at, start + at + found.len_utf8()),
                found,
            });
        }

        let mut chars = token.chars();
        match (chars.next(), chars.next()) {
            (Some(first), second) if looks_numeric(first, second) => self.number(token, span),
            _ => match token {
                "nil" => self.forest.nil(span),
                "true" => self.forest.boolean(true, span),
                "false" => self.forest.boolean(false, span),
                _ => match token.strip_prefix(':') {
                    Some(name) => self.forest.keyword(name, span),
                    None => self.forest.symbol(token, span),
                },
            },
        }
    }

    fn number(&mut self, token: &str, span: Span) -> Result<Datum, SyntaxError> {
        let (negative, unsigned) = match token.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, token.strip_prefix('+').unwrap_or(token)),
        };

        let hex = unsigned
            .strip_prefix("0x")
            .or_else(|| unsigned.strip_prefix("0X"));

        let (radix, base, digits) = match hex {
            Some(digits) => (Radix::Hex, 16, digits),
            None => (Radix::Decimal, 10, unsigned),
        };

        let leading_zero = radix == Radix::Decimal && digits.len() > 1 && digits.starts_with('0');

        if digits.is_empty() || leading_zero || !digits.chars().all(|c| c.is_digit(base)) {
            return Err(SyntaxError::InvalidNumber { span });
        }

        let mut magnitude: u128 = 0;
        for c in digits.chars() {
            magnitude = c
                .to_digit(base)
                .and_then(|digit| {
                    magnitude
                        .checked_mul(u128::from(base))?
                        .checked_add(u128::from(digit))
                })
                .ok_or(SyntaxError::IntegerOverflow { span })?;
        }

        self.forest.int(Int::new(negative, magnitude, radix), span)
    }

    fn skip_trivia(&mut self) -> Result<(), SyntaxError> {
        let text = self.text;
        loop {
            let rest = &text[self.pos..];
            match rest.chars().next() {
                Some(';') => {
                    let comment = &rest[..rest.find('\n').unwrap_or(rest.len())];

                    self.reject_bidi(comment, self.pos)?;

                    self.pos += comment.len();
                }
                Some(c) if c == ',' || c.is_whitespace() => self.pos += c.len_utf8(),
                _ => return Ok(()),
            }
        }
    }

    fn reject_bidi(&self, run: &str, offset: usize) -> Result<(), SyntaxError> {
        match run.char_indices().find(|&(_, c)| is_bidi_control(c)) {
            Some((at, found)) => Err(SyntaxError::BidiControl {
                span: self.span(offset + at, offset + at + found.len_utf8()),
                found,
            }),
            None => Ok(()),
        }
    }

    fn next_form(&mut self, marker: Span, after: &'static str) -> Result<char, SyntaxError> {
        self.skip_trivia()?;

        match self.peek() {
            None | Some(')' | ']' | '}') => Err(SyntaxError::MissingForm {
                span: marker,
                after,
            }),
            Some(c) => Ok(c),
        }
    }

    fn enter(&self, level: u16, at: usize) -> Result<(), SyntaxError> {
        if level < MAX_DEPTH {
            Ok(())
        } else {
            Err(SyntaxError::TooDeep {
                span: self.span(at, at + 1),
            })
        }
    }

    fn peek(&self) -> Option<char> {
        self.text[self.pos..].chars().next()
    }

    fn peek_second(&self) -> Option<char> {
        self.text[self.pos..].chars().nth(1)
    }

    fn span(&self, start: usize, end: usize) -> Span {
        // Positions fit in u32:
        // `SourceMap::load` refuses files of 4 GiB.
        Span {
            file: self.file,
            start: start as u32,
            end: end as u32,
        }
    }
}

#[derive(Clone, Copy)]
enum Shape {
    List,
    Vector,
    Map,
    Set,
    AnonFn,
}

/// Reads the forms of `file` into `forest`,
/// stopping at the first syntax error.
pub fn read(
    forest: &mut Forest,
    sources: &SourceMap,
    file: FileId,
) -> Result<Vec<Datum>, SyntaxError> {
    let mut reader = Reader::new(forest, sources, file);
    let mut forms = Vec::new();

    while let Some(form) = reader.top()? {
        forms.push(form);
    }

    Ok(forms)
}

/// Reads the first form of `file` into `forest`, if it holds one.
pub(crate) fn read_first(
    forest: &mut Forest,
    sources: &SourceMap,
    file: FileId,
) -> Result<Option<Datum>, SyntaxError> {
    Reader::new(forest, sources, file).top()
}

fn after(quote: Quote) -> &'static str {
    match quote {
        Quote::Plain => "the quote",
        Quote::Syntax => "the syntax quote",
        Quote::Unquote => "the unquote",
        Quote::Splice => "the unquote-splicing",
    }
}
