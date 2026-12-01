// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod support;

use std::fmt::Write as _;

use hkc::diag::Diagnostic;
use hkc::fmt::format;
use hkc::source::{SourceMap, Span};
use hkc::syntax::SyntaxError;
use hkc::syntax::forest::{Datum, Forest, Items, Kind};
use hkc::syntax::reader::read;
use proptest::prelude::*;

use support::{PROGRAMS, build, tree};

struct Scatter<'a> {
    forest: &'a Forest,
    choices: &'a [u8],
    next: usize,
    marks: usize,
    out: String,
}

impl Scatter<'_> {
    fn datum(&mut self, datum: Datum) {
        let forest = self.forest;

        for &meta in forest.meta(datum) {
            self.out.push('^');

            self.gap(false);
            self.datum(meta);
            self.gap(true);
        }

        match forest.kind(datum) {
            Kind::List(items) => self.items("(", items, ")"),
            Kind::Vector(items) => self.items("[", items, "]"),
            Kind::Map(items) => self.items("{", items, "}"),
            Kind::Set(items) => self.items("#{", items, "}"),
            Kind::AnonFn(items) => self.items("#(", items, ")"),
            Kind::Quoted(quote, inner) => {
                self.out.push_str(quote.prefix());
                self.gap(false);
                self.datum(inner);
            }
            Kind::Symbol(sym) => self.out.push_str(forest.name(sym)),
            Kind::Nil | Kind::Bool(_) | Kind::Int(_) | Kind::Str(_) | Kind::Keyword(_) => {
                write!(self.out, "{}", forest.display(datum)).unwrap();
            }
        }
    }

    fn items(&mut self, open: &str, items: Items, close: &str) {
        let forest = self.forest;

        self.out.push_str(open);
        self.gap(false);

        for (index, &item) in forest.items(items).iter().enumerate() {
            if index > 0 {
                self.gap(true);
            }

            self.datum(item);
        }

        self.gap(false);
        self.out.push_str(close);
    }

    fn gap(&mut self, separate: bool) {
        let choice = self.choices[self.next % self.choices.len()];

        self.next += 1;

        let (before, comment, after) = match choice % 12 {
            0 if separate => (" ", false, ""),
            0 => ("", false, ""),
            1 => ("  ", false, ""),
            2 => ("\t", false, ""),
            3 => (", ", false, ""),
            4 => (",", false, ""),
            5 => ("\n", false, ""),
            6 => ("\n\n\n", false, ""),
            7 => ("\r\n  ", false, ""),
            8 => (" \u{a0}", false, ""),
            9 => (" ", true, "\n"),
            10 => ("\n", true, "\n\n  "),
            _ => ("", true, "\r\n"),
        };

        self.out.push_str(before);

        if comment {
            write!(self.out, ";mark{}.", self.marks).unwrap();

            self.marks += 1;
        }

        self.out.push_str(after);
    }
}

fn assert_formats(input: &str, expected: &str) {
    assert_eq!(formatted(input), expected);
    assert_eq!(formatted(expected), expected);
}

fn formatted(text: &str) -> String {
    let mut sources = SourceMap::default();
    let file = sources.load("test.hk", text.as_bytes().to_vec()).unwrap();

    format(&sources, file).unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&sources)))
}

fn format_if_readable(bytes: Vec<u8>) {
    let mut sources = SourceMap::default();

    let Ok(file) = sources.load("input.hk", bytes) else {
        return;
    };

    let mut forest = Forest::default();
    let readable = read(&mut forest, &sources, file).is_ok();

    match format(&sources, file) {
        Ok(text) => {
            assert!(readable);

            let copy = sources
                .load("formatted.hk", text.clone().into_bytes())
                .unwrap();

            assert_eq!(format(&sources, copy).unwrap(), text);
        }
        Err(diagnostic) => assert!(!readable, "{}", diagnostic.message),
    }
}

fn comment_marks(text: &str) -> Vec<usize> {
    text.match_indices(";mark")
        .map(|(at, mark)| {
            let digits = &text[at + mark.len()..];
            let end = digits.find('.').unwrap();

            digits[..end].parse().unwrap()
        })
        .collect()
}

#[test]
fn example_programs_are_canonical() {
    for (name, text) in PROGRAMS {
        assert_eq!(formatted(text), text, "{name}");
    }
}

#[test]
fn body_forms_indent_two_columns_past_paren() {
    assert_formats(
        "(defn f [x]\n(let [y x]\ny))\n(lib/defthing a\nb)\n",
        "(defn f [x]\n  (let [y x]\n    y))\n(lib/defthing a\n  b)\n",
    );
}

#[test]
fn calls_align_with_first_argument() {
    assert_formats(
        "(foo a\nb\n   c)\n(:require [a]\n[b])\n",
        "(foo a\n     b\n     c)\n(:require [a]\n          [b])\n",
    );
}

#[test]
fn calls_align_with_head_without_argument_on_its_line() {
    assert_formats("(foo\nbar\n      baz)\n", "(foo\n bar\n baz)\n");
}

#[test]
fn collections_align_with_first_item() {
    assert_formats(
        "[a\nb]\n{:a 1\n:b 2}\n#{a\nb}\n((f) a\nb)\n(1\n2)\n",
        "[a\n b]\n{:a 1\n :b 2}\n#{a\n  b}\n((f) a\n b)\n(1\n 2)\n",
    );
}

#[test]
fn anon_fn_indents_past_its_paren() {
    assert_formats(
        "#(foo a\nb)\n#(when a\nb)\n",
        "#(foo a\n      b)\n#(when a\n   b)\n",
    );
}

#[test]
fn delimiters_hug_their_forms() {
    assert_formats("( a b )\n[\n  1\n  2\n]\n{ }\n", "(a b)\n[1\n 2]\n{}\n");
}

#[test]
fn spacing_inside_line_kept() {
    assert_formats(
        "(def a    1)\n(def b\t2)\n(defcircuit c\n  [^:static    n\n   ^:secret ^u8 x])\n",
        "(def a    1)\n(def b 2)\n(defcircuit c\n  [^:static    n\n   ^:secret ^u8 x])\n",
    );
}

#[test]
fn commas_attach_to_previous_form() {
    assert_formats(
        "[a ,b]\n[a , b]\n[, a]\n[a,, b]\n[a ,]\n",
        "[a, b]\n[a,  b]\n[a]\n[a, b]\n[a,]\n",
    );
}

#[test]
fn blank_lines_collapse_to_one() {
    assert_formats("(a)\n\n\n\n(b)\n(c\n\n\n d)\n", "(a)\n\n(b)\n(c\n\n d)\n");
}

#[test]
fn file_edges_trimmed() {
    assert_formats("\n\n  (a)  \n\n", "(a)\n");
    assert_formats("", "");
    assert_formats(" \n\t\n", "");
}

#[test]
fn crlf_becomes_lf() {
    assert_formats("(a\r\n b)\r\n; c\r\n", "(a\n b)\n; c\n");
}

#[test]
fn comments_keep_text_and_place() {
    assert_formats(
        ";; header\n\n(defn f [x] ; trailing\n;; own line\n(g x))   \n; tail   \n",
        ";; header\n\n(defn f [x] ; trailing\n  ;; own line\n  (g x))\n; tail\n",
    );
}

#[test]
fn closer_after_comment_takes_own_line() {
    assert_formats("[a ; c\n]\n(f a ; c\n)\n", "[a ; c\n ]\n(f a ; c\n   )\n");
}

#[test]
fn comment_after_opener_keeps_its_line() {
    assert_formats("(;c\n a)\n(\n ; c\n a)\n", "( ;c\n a)\n(\n ; c\n a)\n");
}

#[test]
fn atoms_copied_byte_for_byte() {
    assert_formats(
        "[0x0000000000000001 \"\\u{3c3}\" +7 -0]\n",
        "[0x0000000000000001 \"\\u{3c3}\" +7 -0]\n",
    );
}

#[test]
fn multiline_string_moves_column() {
    assert_formats("(foo \"a\nbc\" d\ne)\n", "(foo \"a\nbc\" d\n     e)\n");
}

#[test]
fn metadata_breaks_align_with_item_start() {
    assert_formats("(defn ^:a\nf [])\n", "(defn ^:a\n      f [])\n");
}

#[test]
fn prefixes_hug_their_forms() {
    assert_formats("' x\n^ :a y\n(~@ xs ` z)\n", "'x\n^:a y\n(~@xs `z)\n");
}

#[test]
fn syntax_error_is_reader_diagnostic() {
    let mut sources = SourceMap::default();
    let file = sources.load("test.hk", b"(a".to_vec()).unwrap();

    assert_eq!(
        format(&sources, file),
        Err(Diagnostic::from(SyntaxError::Unclosed {
            open: Span {
                file,
                start: 0,
                end: 1,
            },
            delimiter: "(",
            expected: ')',
        }))
    );
}

#[test]
fn negated_conditionals_and_comment_indent_as_bodies() {
    assert_formats(
        "(when-not a\nb)\n(if-not a\nb\nc)\n(comment a\nb)\n",
        "(when-not a\n  b)\n(if-not a\n  b\n  c)\n(comment a\n  b)\n",
    );
}

#[test]
fn unsafe_mark_hugs_its_form() {
    assert_formats(
        "(publish ^ :unsafe (hint x))\n",
        "(publish ^:unsafe (hint x))\n",
    );
}

proptest! {
    #[test]
    fn scattered_layouts_keep_data_and_comments(
        tree in tree(),
        choices in prop::collection::vec(any::<u8>(), 1..64),
    ) {
        let mut sources = SourceMap::default();
        let origin = sources.load("generated.hk", Vec::new()).unwrap();

        let mut forest = Forest::default();
        let datum = build(&mut forest, Span { file: origin, start: 0, end: 0 }, &tree);

        let mut scatter = Scatter {
            forest: &forest,
            choices: &choices,
            next: 0,
            marks: 0,
            out: String::new(),
        };

        scatter.gap(false);
        scatter.datum(datum);
        scatter.gap(false);

        let marks = scatter.marks;
        let file = sources.load("scattered.hk", scatter.out.into_bytes()).unwrap();
        let text = format(&sources, file).unwrap();

        let copy = sources.load("formatted.hk", text.clone().into_bytes()).unwrap();
        let forms = read(&mut forest, &sources, copy).unwrap();

        assert_eq!(forms.len(), 1);
        assert!(forest.equal(forms[0], datum));
        assert_eq!(comment_marks(&text), (0..marks).collect::<Vec<_>>());
        assert_eq!(format(&sources, copy).unwrap(), text);
    }

    #[test]
    fn arbitrary_bytes_format_when_they_read(
        bytes in prop::collection::vec(any::<u8>(), 0..512),
    ) {
        format_if_readable(bytes);
    }

    #[test]
    fn syntax_like_text_formats_when_it_reads(
        text in "[()\\[\\]{}#'`~@^:;\"\\\\,%a-z0-9xX+\\- \n\t\rσ]{0,160}",
    ) {
        format_if_readable(text.into_bytes());
    }
}
