// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use core::fmt;

use crate::source::{SourceMap, Span};

/// Ranks a diagnostic as an error or a warning.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    /// Fails the compilation.
    Error,

    /// Reports a problem the compilation survives.
    Warning,
}

/// Points a diagnostic at a second place in the source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Note {
    /// The place the note points at.
    pub span: Span,

    /// What the note says about that place.
    pub message: String,
}

/// Reports a problem a pass found in the source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    /// Whether the problem fails the compilation.
    pub severity: Severity,

    /// The source the problem is in; none for one
    /// outside any file, such as a missing file.
    pub span: Option<Span>,

    /// What is wrong, and what was expected.
    pub message: String,

    /// The other places that explain the problem.
    pub notes: Vec<Note>,
}

impl Diagnostic {
    /// Builds an error at `span`.
    pub fn error(span: Option<Span>, message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Error,
            span,
            message: message.into(),
            notes: Vec::new(),
        }
    }

    /// Builds a warning at `span`.
    pub fn warning(span: Option<Span>, message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Warning,
            span,
            message: message.into(),
            notes: Vec::new(),
        }
    }

    /// Adds a note pointing at `span`.
    pub fn with_note(mut self, span: Span, message: impl Into<String>) -> Self {
        self.notes.push(Note {
            span,
            message: message.into(),
        });

        self
    }

    /// Renders the diagnostic as `file:line:column:
    /// severity: message`, then one line in that form per note.
    pub fn display<'a>(&'a self, sources: &'a SourceMap) -> Rendered<'a> {
        Rendered {
            diagnostic: self,
            sources,
        }
    }
}

/// Prints a diagnostic with the lines and columns of its spans.
pub struct Rendered<'a> {
    diagnostic: &'a Diagnostic,
    sources: &'a SourceMap,
}

impl fmt::Display for Rendered<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let severity = match self.diagnostic.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
        };

        if let Some(span) = self.diagnostic.span {
            write_location(self.sources, span, f)?;
        }

        writeln!(f, "{severity}: {}", self.diagnostic.message)?;

        for note in &self.diagnostic.notes {
            write_location(self.sources, note.span, f)?;
            writeln!(f, "note: {}", note.message)?;
        }

        Ok(())
    }
}

fn write_location(sources: &SourceMap, span: Span, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let at = sources.location(span.file, span.start);

    write!(f, "{}:{}:{}: ", sources.name(span.file), at.line, at.column)
}
