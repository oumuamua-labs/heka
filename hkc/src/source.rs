// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::path::Path;

use crate::diag::Diagnostic;

/// Identifies a file of the [`SourceMap`] that added it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FileId(u32);

/// Locates a run of bytes in one source file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Span {
    /// The file that holds the bytes.
    pub file: FileId,

    /// The offset of the first byte.
    pub start: u32,

    /// The offset just past the last byte.
    pub end: u32,
}

/// Places a byte offset on a line and a column.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Location {
    /// The line, counted from 1.
    pub line: u32,

    /// The column, counted from 1 in characters.
    pub column: u32,
}

/// Holds the source files of a compilation and
/// turns their offsets into lines and columns.
#[derive(Debug, Default)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

impl SourceMap {
    /// Adds the file `name` holding `bytes`. Text that is not UTF-8
    /// is kept up to its first bad byte, and the error points at that byte;
    /// text that opens with a byte order mark is kept, and the error points at it.
    pub fn load(&mut self, name: &str, bytes: Vec<u8>) -> Result<FileId, Diagnostic> {
        let Ok(index) = u32::try_from(self.files.len()) else {
            return Err(Diagnostic::error(
                None,
                format!("{name}: too many source files"),
            ));
        };

        if u32::try_from(bytes.len()).is_err() {
            return Err(Diagnostic::error(
                None,
                format!("{name}: a source file must be smaller than 4 GiB"),
            ));
        }

        let file = FileId(index);

        match String::from_utf8(bytes) {
            Ok(text) if text.starts_with('\u{feff}') => {
                self.files.push(SourceFile::new(name, text));

                Err(Diagnostic::error(
                    Some(Span {
                        file,
                        start: 0,
                        end: '\u{feff}'.len_utf8() as u32,
                    }),
                    "byte order mark: expected UTF-8 text without one",
                ))
            }
            Ok(text) => {
                self.files.push(SourceFile::new(name, text));

                Ok(file)
            }
            Err(error) => {
                let valid = error.utf8_error().valid_up_to();
                let prefix = String::from_utf8_lossy(&error.as_bytes()[..valid]).into_owned();
                let offset = valid as u32;

                self.files.push(SourceFile::new(name, prefix));

                Err(Diagnostic::error(
                    Some(Span {
                        file,
                        start: offset,
                        end: offset,
                    }),
                    "invalid UTF-8: expected UTF-8 text",
                ))
            }
        }
    }

    /// Adds module file `label` found under `root` as `load` does,
    /// named by its full path and labeled by its path under that root.
    pub fn load_module(
        &mut self,
        root: &Path,
        label: &str,
        bytes: Vec<u8>,
    ) -> Result<FileId, Diagnostic> {
        let count = self.files.len();
        let loaded = self.load(&format!("{}/{label}", root.display()), bytes);

        if let Some(file) = self.files.get_mut(count) {
            file.label_start = file.name.len() - label.len();
        }

        loaded
    }

    /// Returns the name a file was added under.
    pub fn name(&self, file: FileId) -> &str {
        &self.files[file.0 as usize].name
    }

    /// Returns name labels and emitted Rust give this file, its path
    /// under its Heka root when loaded as module, else its name.
    pub fn label(&self, file: FileId) -> &str {
        let file = &self.files[file.0 as usize];

        &file.name[file.label_start..]
    }

    /// Returns the one file labeled `label`,
    /// `None` where none or several are.
    pub fn labeled(&self, label: &str) -> Option<FileId> {
        let mut found = self
            .files
            .iter()
            .enumerate()
            .filter(|(_, file)| &file.name[file.label_start..] == label)
            .map(|(at, _)| FileId(at as u32));

        match (found.next(), found.next()) {
            (Some(file), None) => Some(file),
            _ => None,
        }
    }

    /// Returns the text of a file.
    pub fn text(&self, file: FileId) -> &str {
        &self.files[file.0 as usize].text
    }

    /// Finds the line and column of a byte offset. An
    /// offset past the end of the file lands at its end.
    pub fn location(&self, file: FileId, offset: u32) -> Location {
        let source = &self.files[file.0 as usize];

        let offset = (offset as usize).min(source.text.len());
        let line = source
            .line_starts
            .partition_point(|&start| start as usize <= offset)
            - 1;

        let start = source.line_starts[line] as usize;
        let column = source.text[start..]
            .char_indices()
            .take_while(|&(at, _)| start + at < offset)
            .count();

        Location {
            line: line as u32 + 1,
            column: column as u32 + 1,
        }
    }
}

#[derive(Debug)]
struct SourceFile {
    name: Box<str>,
    text: Box<str>,
    line_starts: Box<[u32]>,
    label_start: usize,
}

impl SourceFile {
    fn new(name: &str, text: String) -> Self {
        // Offsets fit in u32: `SourceMap::load` refuses files of 4 GiB.
        let line_starts = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(at, _)| at as u32 + 1))
            .collect();

        Self {
            name: name.into(),
            text: text.into_boxed_str(),
            line_starts,
            label_start: 0,
        }
    }
}
