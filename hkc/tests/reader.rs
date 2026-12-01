// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

mod support;

use std::fmt::Write as _;

use hkc::diag::Diagnostic;
use hkc::source::{FileId, Location, SourceMap, Span};
use hkc::syntax::SyntaxError;
use hkc::syntax::forest::{Datum, Forest, Kind, MAX_DEPTH, Quote, Radix};
use hkc::syntax::reader::read;
use proptest::prelude::*;

use support::{PROGRAMS, build, tree};

fn read_ok(text: &str) -> (SourceMap, Forest, FileId, Vec<Datum>) {
    let mut sources = SourceMap::default();
    let mut forest = Forest::default();

    let file = sources.load("test.hk", text.as_bytes().to_vec()).unwrap();
    let forms = read(&mut forest, &sources, file).unwrap();

    (sources, forest, file, forms)
}

fn read_err(text: &str) -> (FileId, SyntaxError) {
    let mut sources = SourceMap::default();
    let mut forest = Forest::default();

    let file = sources.load("test.hk", text.as_bytes().to_vec()).unwrap();
    let error = read(&mut forest, &sources, file).unwrap_err();

    (file, error)
}

fn read_and_round_trip(bytes: Vec<u8>) {
    let mut sources = SourceMap::default();
    let mut forest = Forest::default();

    let Ok(file) = sources.load("input.hk", bytes) else {
        return;
    };

    if let Ok(forms) = read(&mut forest, &sources, file) {
        assert_round_trip(&mut sources, &mut forest, &forms);
    }
}

fn assert_round_trip(sources: &mut SourceMap, forest: &mut Forest, forms: &[Datum]) {
    let printed = print(forest, forms);
    let file = sources
        .load("printed.hk", printed.clone().into_bytes())
        .unwrap();
    let again = read(forest, sources, file).unwrap();

    assert_eq!(again.len(), forms.len());
    assert!(
        forms
            .iter()
            .zip(&again)
            .all(|(&form, &copy)| forest.equal(form, copy))
    );
    assert_eq!(print(forest, &again), printed);
}

fn print(forest: &Forest, forms: &[Datum]) -> String {
    let mut text = String::new();
    for &form in forms {
        writeln!(text, "{}", forest.display(form)).unwrap();
    }

    text
}

fn span(file: FileId, start: u32, end: u32) -> Span {
    Span { file, start, end }
}

#[test]
fn example_programs_read_and_round_trip() {
    for (name, text) in PROGRAMS {
        let mut sources = SourceMap::default();
        let mut forest = Forest::default();
        let file = sources.load(name, text.as_bytes().to_vec()).unwrap();
        let forms = read(&mut forest, &sources, file)
            .unwrap_or_else(|error| panic!("{}", Diagnostic::from(error).display(&sources)));

        assert!(!forms.is_empty());
        assert_round_trip(&mut sources, &mut forest, &forms);
    }
}

#[test]
fn every_form_kind_reads() {
    let text = r#"nil true false 42 -7 +7 0x2A -0x10 "a\n\"b\"\t\u{3c3}" sym m' -> % %1 %& /
b3/compress hekate_keccak::KeccakChiplet :kw :a/b (list 1, 2) [] {:k v, :k2 v2}
#{:bits :word} #(at A % y) 'quoted `(syntax ~unquote ~@splice) ; comment
"#;
    let (_, forest, _, forms) = read_ok(text);
    let printed: Vec<String> = forms
        .iter()
        .map(|&form| forest.display(form).to_string())
        .collect();

    assert_eq!(
        printed,
        [
            "nil",
            "true",
            "false",
            "42",
            "-7",
            "7",
            "0x2a",
            "-0x10",
            "\"a\\n\\\"b\\\"\\tσ\"",
            "sym",
            "m'",
            "->",
            "%",
            "%1",
            "%&",
            "/",
            "b3/compress",
            "hekate_keccak::KeccakChiplet",
            ":kw",
            ":a/b",
            "(list 1 2)",
            "[]",
            "{:k v :k2 v2}",
            "#{:bits :word}",
            "#(at A % y)",
            "'quoted",
            "`(syntax ~unquote ~@splice)",
        ]
    );
    assert!(matches!(
        forest.kind(forms[6]),
        Kind::Int(int) if int.radix() == Radix::Hex && int.magnitude() == 42 && !int.negative()
    ));
    assert!(matches!(
        forest.kind(forms[25]),
        Kind::Quoted(Quote::Plain, _)
    ));
}

#[test]
fn negative_zero_reads_as_zero() {
    let (_, forest, _, forms) = read_ok("-0 -0x0");

    for &form in &forms {
        assert!(matches!(
            forest.kind(form),
            Kind::Int(int) if !int.negative() && int.magnitude() == 0
        ));
    }
}

#[test]
fn metadata_stacks_in_source_order() {
    let (_, forest, _, forms) = read_ok(
        "^:static ^u32 x ^[u64 25] A ^(Path 32) p ^{:protocol :pair} f \
         ^{:views #{:bits :word}} y ^^:b s z",
    );
    let meta: Vec<Vec<String>> = forms
        .iter()
        .map(|&form| {
            forest
                .meta(form)
                .iter()
                .map(|&meta| forest.display(meta).to_string())
                .collect()
        })
        .collect();

    assert_eq!(
        meta,
        [
            vec![":static", "u32"],
            vec!["[u64 25]"],
            vec!["(Path 32)"],
            vec!["{:protocol :pair}"],
            vec!["{:views #{:bits :word}}"],
            vec!["^:b s"],
        ]
    );
    assert_eq!(forest.display(forms[0]).to_string(), "^:static ^u32 x");
}

#[test]
fn long_metadata_chain_reads() {
    let text = format!("{}x", "^:a ".repeat(10_000));
    let (mut sources, mut forest, _, forms) = read_ok(&text);

    assert_eq!(forest.meta(forms[0]).len(), 10_000);
    assert_round_trip(&mut sources, &mut forest, &forms);
}

#[test]
fn spans_cover_source_bytes() {
    let (sources, forest, file, forms) = read_ok("(a [b c])\n  :k σ x");
    let Kind::List(items) = forest.kind(forms[0]) else {
        panic!("{:?}", forest.kind(forms[0]));
    };
    let items = forest.items(items);

    assert_eq!(forest.span(forms[0]), span(file, 0, 9));
    assert_eq!(forest.span(items[0]), span(file, 1, 2));
    assert_eq!(forest.span(items[1]), span(file, 3, 8));
    assert_eq!(forest.span(forms[1]), span(file, 12, 14));
    assert_eq!(forest.span(forms[2]), span(file, 15, 17));
    assert_eq!(forest.span(forms[3]), span(file, 18, 19));
    assert_eq!(sources.location(file, 18), Location { line: 2, column: 8 });
}

#[test]
fn unclosed_form_reported_at_opening_delimiter() {
    let (file, error) = read_err("(defn f [x]\n  (+ x 1)");

    assert_eq!(
        error,
        SyntaxError::Unclosed {
            open: span(file, 0, 1),
            delimiter: "(",
            expected: ')',
        }
    );
}

#[test]
fn innermost_unclosed_form_reported() {
    let (file, error) = read_err("(a [b");

    assert_eq!(
        error,
        SyntaxError::Unclosed {
            open: span(file, 3, 4),
            delimiter: "[",
            expected: ']',
        }
    );

    let (file, error) = read_err("#(a");

    assert_eq!(
        error,
        SyntaxError::Unclosed {
            open: span(file, 0, 2),
            delimiter: "#(",
            expected: ')',
        }
    );
}

#[test]
fn mismatched_close_names_opening_delimiter() {
    let (file, error) = read_err("(a\n  [b c)");

    assert_eq!(
        error,
        SyntaxError::MismatchedClose {
            open: span(file, 5, 6),
            delimiter: "[",
            close: span(file, 9, 10),
            expected: ']',
            found: ')',
        }
    );
}

#[test]
fn unexpected_close_rejected() {
    let (file, error) = read_err("a )");

    assert_eq!(
        error,
        SyntaxError::UnexpectedClose {
            span: span(file, 2, 3),
            found: ')',
        }
    );
}

#[test]
fn missing_form_after_quote_rejected() {
    let (file, error) = read_err("'");

    assert_eq!(
        error,
        SyntaxError::MissingForm {
            span: span(file, 0, 1),
            after: "the quote",
        }
    );

    let (file, error) = read_err("(a ~@)");

    assert_eq!(
        error,
        SyntaxError::MissingForm {
            span: span(file, 3, 5),
            after: "the unquote-splicing",
        }
    );
}

#[test]
fn missing_form_after_metadata_rejected() {
    let (file, error) = read_err("^:a");

    assert_eq!(
        error,
        SyntaxError::MissingForm {
            span: span(file, 0, 1),
            after: "its metadata",
        }
    );

    let (file, error) = read_err("(^)");

    assert_eq!(
        error,
        SyntaxError::MissingForm {
            span: span(file, 1, 2),
            after: "`^`",
        }
    );
}

#[test]
fn unterminated_string_reported_at_opening_quote() {
    let (file, error) = read_err("(a \"bc");

    assert_eq!(
        error,
        SyntaxError::UnterminatedString {
            open: span(file, 3, 4),
        }
    );

    let (file, error) = read_err("\"a\\");

    assert_eq!(
        error,
        SyntaxError::UnterminatedString {
            open: span(file, 0, 1),
        }
    );
}

#[test]
fn invalid_escapes_rejected() {
    for (text, start, end) in [
        ("\"a\\qb\"", 2, 4),
        ("\"\\u{110000}\"", 1, 11),
        ("\"\\u41\"", 1, 3),
    ] {
        let (file, error) = read_err(text);

        assert_eq!(
            error,
            SyntaxError::InvalidEscape {
                span: span(file, start, end),
            }
        );
    }
}

#[test]
fn invalid_numbers_rejected() {
    for (text, end) in [("12ab", 4), ("007", 3), ("0x", 2), ("-0xg", 4), ("1.5", 3)] {
        let (file, error) = read_err(text);

        assert_eq!(
            error,
            SyntaxError::InvalidNumber {
                span: span(file, 0, end),
            }
        );
    }
}

#[test]
fn integer_beyond_128_bits_rejected() {
    let (_, forest, _, forms) = read_ok("340282366920938463463374607431768211455");

    assert!(matches!(
        forest.kind(forms[0]),
        Kind::Int(int) if int.magnitude() == u128::MAX
    ));

    let (file, error) = read_err("340282366920938463463374607431768211456");

    assert_eq!(
        error,
        SyntaxError::IntegerOverflow {
            span: span(file, 0, 39),
        }
    );
}

#[test]
fn invalid_names_rejected() {
    for (text, end) in [
        ("::kw", 4),
        (":", 1),
        ("foo:", 4),
        ("a/b/c", 5),
        ("a/", 2),
        ("/a", 2),
    ] {
        let (file, error) = read_err(text);

        assert_eq!(
            error,
            SyntaxError::InvalidName {
                span: span(file, 0, end),
            }
        );
    }
}

#[test]
fn unknown_dispatch_rejected() {
    for (text, end) in [("#", 1), ("#\"re\"", 2)] {
        let (file, error) = read_err(text);

        assert_eq!(
            error,
            SyntaxError::InvalidDispatch {
                span: span(file, 0, end),
            }
        );
    }
}

#[test]
fn deref_and_character_literals_rejected() {
    let (file, error) = read_err("@x");

    assert_eq!(
        error,
        SyntaxError::Unsupported {
            span: span(file, 0, 1),
            what: "deref `@`",
        }
    );

    let (file, error) = read_err("\\a");

    assert_eq!(
        error,
        SyntaxError::Unsupported {
            span: span(file, 0, 1),
            what: "a character literal",
        }
    );
}

#[test]
fn odd_map_reports_key_without_value() {
    let (file, error) = read_err("{:a 1 :b}");

    assert_eq!(
        error,
        SyntaxError::OddMap {
            key: span(file, 6, 8),
        }
    );
}

#[test]
fn metadata_on_literals_rejected() {
    for (text, start, end) in [("^:a 1", 4, 5), ("^:a :k", 4, 6), ("^:a 'x", 4, 6)] {
        let (file, error) = read_err(text);

        assert_eq!(
            error,
            SyntaxError::MetaTarget {
                span: span(file, start, end),
            }
        );
    }
}

#[test]
fn invalid_metadata_forms_rejected() {
    for (text, end) in [("^1 x", 2), ("^#{:a} x", 6)] {
        let (file, error) = read_err(text);

        assert_eq!(
            error,
            SyntaxError::MetaForm {
                span: span(file, 1, end),
            }
        );
    }
}

#[test]
fn nested_anon_fn_rejected() {
    let (file, error) = read_err("#(a #(b))");

    assert_eq!(
        error,
        SyntaxError::NestedAnonFn {
            span: span(file, 4, 6),
        }
    );
}

#[test]
fn nesting_beyond_max_depth_rejected() {
    let depth = usize::from(MAX_DEPTH);
    let deepest = format!("{}{}", "(".repeat(depth), ")".repeat(depth));
    let (_, _, _, forms) = read_ok(&deepest);

    assert_eq!(forms.len(), 1);

    let level = u32::from(MAX_DEPTH);
    let (file, error) = read_err(&"(".repeat(100_000));

    assert_eq!(
        error,
        SyntaxError::TooDeep {
            span: span(file, level, level + 1),
        }
    );

    let (file, error) = read_err(&format!("{}x", "'".repeat(depth + 1)));

    assert_eq!(
        error,
        SyntaxError::TooDeep {
            span: span(file, level, level + 1),
        }
    );
}

#[test]
fn discard_rejected() {
    let (file, error) = read_err("#_ x");

    assert_eq!(
        error,
        SyntaxError::Unsupported {
            span: span(file, 0, 2),
            what: "discard `#_`",
        }
    );
}

#[test]
fn invisible_characters_in_names_rejected() {
    for (text, start, found) in [
        ("ro\u{200b}ot", 2, '\u{200b}'),
        ("(def \u{202e}x 1)", 5, '\u{202e}'),
        (":k\u{feff}", 2, '\u{feff}'),
        ("\u{3164}", 0, '\u{3164}'),
        ("a\u{e0041}", 1, '\u{e0041}'),
    ] {
        let (file, error) = read_err(text);
        let end = start + found.len_utf8() as u32;

        assert_eq!(
            error,
            SyntaxError::Invisible {
                span: span(file, start, end),
                found,
            }
        );
    }
}

#[test]
fn bidi_controls_outside_escapes_rejected() {
    for (text, start, found) in [
        ("\"admin\u{202e}\"", 6, '\u{202e}'),
        ("; \u{2066}x\n1", 2, '\u{2066}'),
        ("(f \"a\u{200f}b\")", 5, '\u{200f}'),
    ] {
        let (file, error) = read_err(text);
        let end = start + found.len_utf8() as u32;

        assert_eq!(
            error,
            SyntaxError::BidiControl {
                span: span(file, start, end),
                found,
            }
        );
    }

    let (_, forest, _, forms) = read_ok("\"\\u{202e}\\u{200b}\"");

    assert_eq!(
        forest.display(forms[0]).to_string(),
        "\"\\u{202e}\\u{200b}\""
    );
}

#[test]
fn unsafe_mark_round_trips() {
    let (mut sources, mut forest, _, forms) = read_ok("^:unsafe (hint x)");

    assert_eq!(forest.display(forms[0]).to_string(), "^:unsafe (hint x)");
    assert_round_trip(&mut sources, &mut forest, &forms);
}

proptest! {
    #[test]
    fn generated_data_round_trips(tree in tree()) {
        let mut sources = SourceMap::default();
        let origin = sources.load("generated.hk", Vec::new()).unwrap();
        let mut forest = Forest::default();
        let at = span(origin, 0, 0);
        let datum = build(&mut forest, at, &tree);

        assert_round_trip(&mut sources, &mut forest, &[datum]);
    }

    #[test]
    fn arbitrary_bytes_never_panic(bytes in prop::collection::vec(any::<u8>(), 0..512)) {
        read_and_round_trip(bytes);
    }

    #[test]
    fn syntax_like_text_never_panics(
        text in "[()\\[\\]{}#'`~@^:;\"\\\\,%a-z0-9xX+\\- \nσ]{0,160}",
    ) {
        read_and_round_trip(text.into_bytes());
    }
}
