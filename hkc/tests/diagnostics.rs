// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use hkc::diag::Diagnostic;
use hkc::source::{Location, SourceMap};
use hkc::syntax::forest::Forest;
use hkc::syntax::reader::read;

fn read_failure(text: &str) -> (SourceMap, Diagnostic) {
    let mut sources = SourceMap::default();
    let mut forest = Forest::default();

    let file = sources.load("prog.hk", text.as_bytes().to_vec()).unwrap();
    let error = read(&mut forest, &sources, file).unwrap_err();

    (sources, Diagnostic::from(error))
}

#[test]
fn diagnostic_names_file_line_and_column() {
    let (sources, diagnostic) = read_failure("(a\n  [b c)");

    assert_eq!(
        diagnostic.display(&sources).to_string(),
        "prog.hk:2:7: error: expected `]` to close `[`, found `)`\n\
         prog.hk:2:3: note: `[` opened here\n",
    );
}

#[test]
fn unclosed_form_diagnostic_points_at_opening() {
    let (sources, diagnostic) = read_failure("\n  (defn f [x] x");

    assert_eq!(
        diagnostic.display(&sources).to_string(),
        "prog.hk:2:3: error: unclosed `(`: expected `)` before the end of the file\n",
    );
}

#[test]
fn invalid_utf8_reported_at_first_bad_byte() {
    let mut sources = SourceMap::default();
    let diagnostic = sources.load("bad.hk", b"ab\n\xffcd".to_vec()).unwrap_err();

    assert_eq!(
        diagnostic.display(&sources).to_string(),
        "bad.hk:2:1: error: invalid UTF-8: expected UTF-8 text\n",
    );
    assert_eq!(
        diagnostic.span.map(|span| sources.text(span.file)),
        Some("ab\n")
    );
}

#[test]
fn diagnostic_without_span_renders_message_alone() {
    let sources = SourceMap::default();
    let diagnostic = Diagnostic::error(None, "missing.hk: no such file");

    assert_eq!(
        diagnostic.display(&sources).to_string(),
        "error: missing.hk: no such file\n",
    );
}

#[test]
fn columns_count_characters() {
    let mut sources = SourceMap::default();
    let file = sources
        .load("wide.hk", "σσx\nab".as_bytes().to_vec())
        .unwrap();

    assert_eq!(sources.location(file, 4), Location { line: 1, column: 3 });
    assert_eq!(sources.location(file, 6), Location { line: 2, column: 1 });
    assert_eq!(
        sources.location(file, 1_000),
        Location { line: 2, column: 3 }
    );
}

#[test]
fn byte_order_mark_reported_at_start() {
    let mut sources = SourceMap::default();
    let diagnostic = sources
        .load("bom.hk", b"\xef\xbb\xbf(ns app)".to_vec())
        .unwrap_err();

    assert_eq!(
        diagnostic.display(&sources).to_string(),
        "bom.hk:1:1: error: byte order mark: expected UTF-8 text without one\n",
    );
}

#[test]
fn invisible_and_bidi_characters_named_by_code_point() {
    let (sources, diagnostic) = read_failure("ro\u{200b}ot");

    assert_eq!(
        diagnostic.display(&sources).to_string(),
        "prog.hk:1:3: error: invisible character U+200B in a name\n",
    );

    let (sources, diagnostic) = read_failure("\"a\u{202e}\"");

    assert_eq!(
        diagnostic.display(&sources).to_string(),
        "prog.hk:1:3: error: text-direction control U+202E outside a `\\u{...}` escape\n",
    );
}
