// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

pub mod forest;
pub mod reader;

pub(crate) mod header;

use crate::diag::Diagnostic;
use crate::source::Span;

use forest::MAX_DEPTH;

/// Tells why the reader rejected some text,
/// or a forest refused to build a datum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SyntaxError {
    /// A form runs to the end of the file;
    /// `open` is its opening delimiter.
    Unclosed {
        open: Span,
        delimiter: &'static str,
        expected: char,
    },

    /// A form opened at `open` is closed at `close` by the wrong delimiter.
    MismatchedClose {
        open: Span,
        delimiter: &'static str,
        close: Span,
        expected: char,
        found: char,
    },

    /// A closing delimiter appears where no form is open.
    UnexpectedClose { span: Span, found: char },

    /// A quote or a `^` has no form after it.
    MissingForm { span: Span, after: &'static str },

    /// A string opened at `open` never closes.
    UnterminatedString { open: Span },

    /// A string holds an escape other than `\n`, `\t`,
    /// `\r`, `\0`, `\\`, `\"` and `\u{...}`.
    InvalidEscape { span: Span },

    /// A token starts like a number but is not one.
    InvalidNumber { span: Span },

    /// An integer literal needs more than 128 bits.
    IntegerOverflow { span: Span },

    /// A token is neither a symbol nor a keyword,
    /// as `::k`, `a:` and `a/b/c` are not.
    InvalidName { span: Span },

    /// A name holds `found`, a character that shows nothing:
    /// a format or default-ignorable code point.
    Invisible { span: Span, found: char },

    /// A string or a comment holds `found`, a raw control
    /// that reorders how the surrounding text shows.
    BidiControl { span: Span, found: char },

    /// A `#` is followed by neither `(` nor `{`.
    InvalidDispatch { span: Span },

    /// The text uses a Clojure form Heka leaves out, named by `what`.
    Unsupported { span: Span, what: &'static str },

    /// A map literal ends with `key`, which has no value.
    OddMap { key: Span },

    /// A `^` is followed by a form that cannot be metadata.
    MetaForm { span: Span },

    /// Metadata precedes a form that cannot carry it.
    MetaTarget { span: Span },

    /// A `#(...)` sits inside another `#(...)`.
    NestedAnonFn { span: Span },

    /// Forms nest deeper than [`MAX_DEPTH`].
    TooDeep { span: Span },

    /// The forest has no 32-bit index left.
    Full { span: Span },
}

impl SyntaxError {
    /// Returns the span the error points at.
    pub fn span(self) -> Span {
        match self {
            Self::Unclosed { open, .. } | Self::UnterminatedString { open } => open,
            Self::MismatchedClose { close, .. } => close,
            Self::OddMap { key } => key,
            Self::UnexpectedClose { span, .. }
            | Self::MissingForm { span, .. }
            | Self::Unsupported { span, .. }
            | Self::InvalidEscape { span }
            | Self::InvalidNumber { span }
            | Self::IntegerOverflow { span }
            | Self::InvalidName { span }
            | Self::Invisible { span, .. }
            | Self::BidiControl { span, .. }
            | Self::InvalidDispatch { span }
            | Self::MetaForm { span }
            | Self::MetaTarget { span }
            | Self::NestedAnonFn { span }
            | Self::TooDeep { span }
            | Self::Full { span } => span,
        }
    }
}

impl From<SyntaxError> for Diagnostic {
    fn from(error: SyntaxError) -> Self {
        let span = Some(error.span());

        match error {
            SyntaxError::Unclosed {
                delimiter,
                expected,
                ..
            } => Diagnostic::error(
                span,
                format!("unclosed `{delimiter}`: expected `{expected}` before the end of the file"),
            ),
            SyntaxError::MismatchedClose {
                open,
                delimiter,
                expected,
                found,
                ..
            } => Diagnostic::error(
                span,
                format!("expected `{expected}` to close `{delimiter}`, found `{found}`"),
            )
            .with_note(open, format!("`{delimiter}` opened here")),
            SyntaxError::UnexpectedClose { found, .. } => {
                Diagnostic::error(span, format!("unexpected `{found}`: no form is open"))
            }
            SyntaxError::MissingForm { after, .. } => {
                Diagnostic::error(span, format!("expected a form after {after}"))
            }
            SyntaxError::UnterminatedString { .. } => {
                Diagnostic::error(span, "unterminated string: expected a closing `\"`")
            }
            SyntaxError::InvalidEscape { .. } => Diagnostic::error(
                span,
                "invalid escape: expected \\n, \\t, \\r, \\0, \\\\, \\\" or \\u{...}",
            ),
            SyntaxError::InvalidNumber { .. } => Diagnostic::error(
                span,
                "invalid number: expected decimal digits without a leading zero, or 0x and hex digits",
            ),
            SyntaxError::IntegerOverflow { .. } => {
                Diagnostic::error(span, "integer literal exceeds 128 bits")
            }
            SyntaxError::InvalidName { .. } => {
                Diagnostic::error(span, "invalid name: expected a symbol or a keyword")
            }
            SyntaxError::Invisible { found, .. } => Diagnostic::error(
                span,
                format!("invisible character U+{:04X} in a name", u32::from(found)),
            ),
            SyntaxError::BidiControl { found, .. } => Diagnostic::error(
                span,
                format!(
                    "text-direction control U+{:04X} outside a `\\u{{...}}` escape",
                    u32::from(found)
                ),
            ),
            SyntaxError::InvalidDispatch { .. } => {
                Diagnostic::error(span, "expected `(` or `{` after `#`")
            }
            SyntaxError::Unsupported { what, .. } => {
                Diagnostic::error(span, format!("{what} is not supported"))
            }
            SyntaxError::OddMap { .. } => {
                Diagnostic::error(span, "map key without a value: expected a value after it")
            }
            SyntaxError::MetaForm { .. } => Diagnostic::error(
                span,
                "invalid metadata: expected a keyword, symbol, string, map, vector or list",
            ),
            SyntaxError::MetaTarget { .. } => {
                Diagnostic::error(span, "metadata attaches only to a symbol or a collection")
            }
            SyntaxError::NestedAnonFn { .. } => {
                Diagnostic::error(span, "`#(` cannot nest inside another `#(`")
            }
            SyntaxError::TooDeep { .. } => {
                Diagnostic::error(span, format!("forms nest deeper than {MAX_DEPTH} levels"))
            }
            SyntaxError::Full { .. } => {
                Diagnostic::error(span, "too many forms in one compilation")
            }
        }
    }
}
