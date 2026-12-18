// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::env;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use blake3::hazmat::{ChainingValue, Mode, merge_subtrees_non_root};
use hkc::eval::{Interpreter, Limits};
use hkc::project::{Project, Static};
use hkc::source::SourceMap;
use proptest::prelude::*;
use tempfile::TempDir;

const PROGRAMS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs");
const MIX: &str = include_str!("programs/app/mix.hk");

type Pin = (String, blake3::Hash);

struct Case {
    roots: &'static [&'static str],
    files: &'static [(&'static str, &'static str)],
    entry: &'static str,
    expected: &'static str,
}

const ERRORS: &[Case] = &[
    Case {
        roots: &["."],
        files: &[],
        entry: "(ns main (:require [nowhere.x]))",
        expected: "test.hk:1:20: error: namespace `nowhere.x` needs nowhere/x.hk under \
                   a Heka root, and none holds it: ROOT\n",
    },
    Case {
        roots: &["one", "two"],
        files: &[("one/dup.hk", "(ns dup)"), ("two/dup.hk", "(ns dup)")],
        entry: "(ns main (:require [dup]))",
        expected: "test.hk:1:20: error: namespace `dup` is in two roots: \
                   ROOT/one/dup.hk and ROOT/two/dup.hk\n",
    },
    Case {
        roots: &["."],
        files: &[
            ("a.hk", "(ns a (:require [b]))"),
            ("b.hk", "(ns b (:require [a]))"),
        ],
        entry: "(ns main (:require [a]))",
        expected: "ROOT/b.hk:1:17: error: require cycle: `a` -> `b` -> `a`\n\
                   ROOT/a.hk:1:17: note: `b` is required here\n",
    },
    Case {
        roots: &["."],
        files: &[],
        entry: "(ns main (:require [main]))",
        expected: "test.hk:1:20: error: require cycle: `main` -> `main`\n",
    },
    Case {
        roots: &["."],
        files: &[("lib/m.hk", "(ns lib.n)")],
        entry: "(ns main (:require [lib.m]))",
        expected: "ROOT/lib/m.hk:1:5: error: expected namespace `lib.m`, which the \
                   file's path names, found `lib.n`\n\
                   test.hk:1:20: note: required here\n",
    },
    Case {
        roots: &["."],
        files: &[("lib/e.hk", "(def x 1)")],
        entry: "(ns main (:require [lib.e]))",
        expected: "ROOT/lib/e.hk:1:1: error: expected `(ns lib.e)` first, the namespace \
                   the file's path names\n\
                   test.hk:1:20: note: required here\n",
    },
    Case {
        roots: &["."],
        files: &[],
        entry: "(ns main) (ns other)",
        expected: "test.hk:1:11: error: `ns` expects to be the first form of its file\n",
    },
    Case {
        roots: &["."],
        files: &[],
        entry: "(def x 1) (ns main)",
        expected: "test.hk:1:11: error: `ns` expects to be the first form of its file\n",
    },
    Case {
        roots: &["."],
        files: &[("a.hk", "(ns a)"), ("b.hk", "(ns b)")],
        entry: "(ns main (:require [a :as x] [b :as x]))",
        expected: "test.hk:1:30: error: alias `x` is bound twice\n",
    },
    Case {
        roots: &["."],
        files: &[("a.hk", "(ns a)"), ("b.hk", "(ns b)")],
        entry: "(ns main (:require [a :as b] [b]))",
        expected: "test.hk:1:20: error: alias `b` is also the name of a namespace in scope\n",
    },
    Case {
        roots: &["."],
        files: &[
            ("a.hk", "(ns a (:require [b]))"),
            ("b.hk", "(ns b)"),
            ("c.hk", "(ns c)"),
        ],
        entry: "(ns main (:require [a] [c :as b]))",
        expected: "test.hk:1:24: error: alias `b` is also the name of a namespace in scope\n",
    },
    Case {
        roots: &["."],
        files: &[],
        entry: "(ns main) (zz/f)",
        expected: "test.hk:1:12: error: unknown namespace `zz`\n",
    },
    Case {
        roots: &["."],
        files: &[("a.hk", "(ns a)")],
        entry: "(ns main (:require [a])) a/nope",
        expected: "test.hk:1:26: error: unknown name `a/nope`\n",
    },
    Case {
        roots: &["."],
        files: &[("a.hk", "(ns a) (defn- secret [] 1)")],
        entry: "(ns main (:require [a])) (a/secret)",
        expected: "test.hk:1:27: error: `a/secret` is private to `a`\n",
    },
    Case {
        roots: &["."],
        files: &[("a.hk", "(ns a) (def ^{:private true} secret 1)")],
        entry: "(ns main (:require [a])) a/secret",
        expected: "test.hk:1:26: error: `a/secret` is private to `a`\n",
    },
    Case {
        roots: &["."],
        files: &[("a.hk", "(ns a) (defn secret {:private true} [] 1)")],
        entry: "(ns main (:require [a])) (a/secret)",
        expected: "test.hk:1:27: error: `a/secret` is private to `a`\n",
    },
    Case {
        roots: &["."],
        files: &[("p.hk", "(ns p) (def x 1)"), ("q.hk", "(ns q) p/x")],
        entry: "(ns main (:require [p] [q]))",
        expected: "ROOT/q.hk:1:8: error: `p` is loaded, and this namespace does not require it\n",
    },
    Case {
        roots: &["."],
        files: &[],
        entry: "(ns)",
        expected: "test.hk:1:1: error: `ns` expects a namespace name\n",
    },
    Case {
        roots: &["."],
        files: &[],
        entry: "(ns a?b)",
        expected: "test.hk:1:5: error: namespace and alias names are dot-separated \
                   segments of ASCII letters, digits, `-` and `_`\n",
    },
    Case {
        roots: &["."],
        files: &[("a.hk", "(ns a)")],
        entry: "(ns main (:require [a :as x/y]))",
        expected: "test.hk:1:27: error: namespace and alias names are dot-separated \
                   segments of ASCII letters, digits, `-` and `_`\n",
    },
    Case {
        roots: &["."],
        files: &[],
        entry: "(ns main (:use a))",
        expected: "test.hk:1:10: error: `ns` expects `(:require ...)` clauses after its name\n",
    },
    Case {
        roots: &["."],
        files: &[("a.hk", "(ns a)")],
        entry: "(ns main (:require [a :refer [f]]))",
        expected: "test.hk:1:20: error: `:require` takes a namespace, `[namespace]` or \
                   `[namespace :as alias]`\n",
    },
];

fn scratch(files: &[(&str, &str)]) -> (TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();

    for (path, text) in files {
        let path = base.join(path);

        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    (dir, base)
}

fn outcome(
    project: &Project,
    interp: &mut Interpreter,
    sources: &mut SourceMap,
    entry: &str,
) -> String {
    let file = sources.load("test.hk", entry.as_bytes().to_vec()).unwrap();

    match project.load(interp, sources, file) {
        Ok(value) => interp.print(&value).unwrap(),
        Err(diagnostic) => diagnostic.display(sources).to_string(),
    }
}

fn run(files: &[(&str, &str)], entry: &str) -> String {
    let (_dir, base) = scratch(files);
    let project = Project::new(&[&base]).unwrap();

    let mut interp = Interpreter::new(Limits::default()).unwrap();
    let mut sources = SourceMap::default();

    outcome(&project, &mut interp, &mut sources, entry)
}

fn words(words: &[u32; 8]) -> String {
    let words: Vec<String> = words.iter().map(u32::to_string).collect();

    format!("[{}]", words.join(" "))
}

fn merkle_root(leaf: &[u32; 8], path: &[(bool, [u32; 8])]) -> Vec<u32> {
    let project = Project::new(&[PROGRAMS]).unwrap();

    let mut interp = Interpreter::new(Limits::default()).unwrap();
    let mut sources = SourceMap::default();

    let bits: Vec<&str> = path
        .iter()
        .map(|&(bit, _)| match bit {
            true => "true",
            false => "false",
        })
        .collect();

    let siblings: Vec<String> = path.iter().map(|(_, sibling)| words(sibling)).collect();

    let entry = format!(
        "(ns test.merkle (:require [lib.merkle :as merkle]))\n\
         (merkle/root {} (as (merkle/Path {}) {{:bits [{}] :sibs [{}]}}))",
        words(leaf),
        path.len(),
        bits.join(" "),
        siblings.join(" ")
    );

    let file = sources.load("test.hk", entry.into_bytes()).unwrap();

    let value = project
        .load(&mut interp, &mut sources, file)
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.display(&sources)));

    value
        .items()
        .unwrap()
        .iter()
        .map(|item| item.word().unwrap().1 as u32)
        .collect()
}

fn reference_root(leaf: &[u32; 8], path: &[(bool, [u32; 8])]) -> Vec<u32> {
    let mut node = chaining_value(leaf);
    for (bit, sibling) in path {
        let sibling = chaining_value(sibling);

        let (left, right) = match bit {
            true => (sibling, node),
            false => (node, sibling),
        };

        node = merge_subtrees_non_root(&left, &right, Mode::Hash);
    }

    node.chunks(4)
        .map(|chunk| u32::from_le_bytes(chunk.try_into().unwrap()))
        .collect()
}

fn chaining_value(words: &[u32; 8]) -> ChainingValue {
    let mut bytes = [0; 32];
    for (chunk, word) in bytes.chunks_mut(4).zip(words) {
        chunk.copy_from_slice(&word.to_le_bytes());
    }

    bytes
}

fn package(name: &str, extra: &str) -> String {
    format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{extra}")
}

fn lock(manifest: &Path) {
    let cargo = env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"));

    let output = Command::new(cargo)
        .args(["generate-lockfile", "--offline", "--manifest-path"])
        .arg(manifest)
        .output()
        .unwrap();

    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn outcomes(project: &Project, base: &Path, entries: &[(&str, &str)]) -> Vec<String> {
    entries
        .iter()
        .filter_map(|&(entry, expected)| {
            let mut interp = Interpreter::new(Limits::default()).unwrap();
            let mut sources = SourceMap::default();

            let got = outcome(project, &mut interp, &mut sources, entry)
                .replace(base.to_str().unwrap(), "ROOT");

            (got != expected).then(|| format!("{entry}\n    want: {expected}\n    got:  {got}"))
        })
        .collect()
}

fn loaded(project: &Project, name: &str) -> Result<Vec<(String, Option<Pin>)>, String> {
    let instance = project
        .target()
        .unwrap()
        .instances()
        .iter()
        .find(|instance| instance.name == name)
        .unwrap();

    let mut interp = Interpreter::new(Limits::default()).unwrap();
    let mut sources = SourceMap::default();

    let loaded = project
        .load_circuit(
            &mut interp,
            &mut sources,
            &instance.circuit,
            &instance.statics,
        )
        .map_err(|diagnostic| diagnostic.display(&sources).to_string())?;

    Ok(loaded
        .into_iter()
        .map(|arg| (interp.print(&arg.value).unwrap(), arg.file))
        .collect())
}

#[test]
fn requires_resolve_through_aliases_and_full_names() {
    let files = [
        (
            "shapes/square.hk",
            "(ns shapes.square)\n\
             (defn- times [x y] (* x y))\n\
             (defn square [x] (times x x))",
        ),
        (
            "shapes/area.hk",
            "(ns shapes.area (:require [shapes.square :as sq]))\n\
             (defn area [x] (sq/square x))",
        ),
    ];

    let entry = "(ns app (:require [shapes.area :as area] [shapes.square]))\n\
                 [(area/area 3) (shapes.square/square 4)]";

    assert_eq!(run(&files, entry), "[9 16]");
}

#[test]
fn syntax_quote_names_aliased_vars_by_full_namespace() {
    let files = [
        ("m/util.hk", "(ns m.util)\n(defn double [x] (* 2 x))"),
        (
            "m/macros.hk",
            "(ns m.macros (:require [m.util :as u]))\n\
             (defmacro twice [x] `(u/double ~x))\n\
             (def target `u/double)",
        ),
    ];

    let entry = "(ns app (:require [m.macros :as mm]))\n\
                 [(mm/twice 3) mm/target (macroexpand '(mm/twice 3))]";

    assert_eq!(run(&files, entry), "[6 m.util/double (m.util/double 3)]");
}

#[test]
fn loaded_namespaces_load_once() {
    let (_dir, base) = scratch(&[(
        "geo/shape.hk",
        "(ns geo.shape)\n\
         (defstruct Box [n] {:sides [u8 n]})\n\
         (defn sides [^Box b] (:sides b))",
    )]);

    let project = Project::new(&[&base]).unwrap();

    let mut interp = Interpreter::new(Limits::default()).unwrap();
    let mut sources = SourceMap::default();

    let first = "(ns one (:require [geo.shape :as s]))\n\
                 (def box (as (s/Box 2) {:sides [1 2]}))";

    let second = "(ns two (:require [geo.shape :as s] [one]))\n\
                  (s/sides one/box)";

    assert_eq!(outcome(&project, &mut interp, &mut sources, first), "nil");
    assert_eq!(
        outcome(&project, &mut interp, &mut sources, second),
        "[(as u8 1) (as u8 2)]"
    );
}

#[test]
fn module_errors_point_at_offending_form() {
    let failures: Vec<String> = ERRORS
        .iter()
        .filter_map(|case| {
            let (_dir, base) = scratch(case.files);
            let roots: Vec<PathBuf> = case.roots.iter().map(|root| base.join(root)).collect();
            let project = Project::new(&roots).unwrap();

            let mut interp = Interpreter::new(Limits::default()).unwrap();
            let mut sources = SourceMap::default();

            let got = outcome(&project, &mut interp, &mut sources, case.entry)
                .replace(base.to_str().unwrap(), "ROOT");

            (got != case.expected).then(|| {
                format!(
                    "{}\n    want: {}\n    got:  {got}",
                    case.entry, case.expected
                )
            })
        })
        .collect();

    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

#[test]
fn interpreter_refuses_require_of_unloaded_namespace() {
    let mut interp = Interpreter::new(Limits::default()).unwrap();
    let mut sources = SourceMap::default();

    let file = sources
        .load("test.hk", b"(ns main (:require [nowhere]))".to_vec())
        .unwrap();

    let rendered = interp
        .load(&sources, file)
        .unwrap_err()
        .display(&sources)
        .to_string();

    assert_eq!(
        rendered,
        "test.hk:1:20: error: unknown namespace `nowhere`\n"
    );
}

#[test]
fn discover_takes_declared_root_over_default() {
    let shapes = package("shapes", "\n[package.metadata.heka]\nroot = \"heka\"\n");

    let app = package(
        "app",
        "\n[dependencies]\nplain = { path = \"../plain\" }\nshapes = { path = \"../shapes\" }\n",
    );

    let plain = package("plain", "");

    let (_dir, base) = scratch(&[
        (
            "Cargo.toml",
            "[workspace]\nmembers = [\"app\", \"plain\", \"shapes\"]\nresolver = \"3\"\n",
        ),
        ("app/Cargo.toml", &app),
        ("app/src/lib.rs", ""),
        (
            "app/hk/app/main.hk",
            "(ns app.main (:require [shapes.square :as sq]))\n(defn area [x] (sq/square x))",
        ),
        ("plain/Cargo.toml", &plain),
        ("plain/src/lib.rs", ""),
        ("shapes/Cargo.toml", &shapes),
        ("shapes/src/lib.rs", ""),
        (
            "shapes/heka/shapes/square.hk",
            "(ns shapes.square)\n(defn square [x] (* x x))",
        ),
        (
            "shapes/hk/shapes/square.hk",
            "(ns shapes.square)\n(defn square [x] 0)",
        ),
    ]);

    lock(&base.join("Cargo.toml"));

    let project = Project::discover(&base.join("app/Cargo.toml"))
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.message));

    let roots = [base.join("app/hk"), base.join("shapes/heka")];

    assert_eq!(project.roots(), roots.as_slice());

    let mut interp = Interpreter::new(Limits::default()).unwrap();
    let mut sources = SourceMap::default();

    let entry = "(ns test.app (:require [app.main :as m]))\n(m/area 7)";

    assert_eq!(outcome(&project, &mut interp, &mut sources, entry), "49");
}

#[test]
fn discover_refuses_roots_out_of_place() {
    let cases = [
        (
            "root = \"missing\"",
            None,
            "package `bad`: cannot open the Heka root ROOT/bad/missing: ",
        ),
        (
            "root = \"../outside\"",
            Some("outside/x.hk"),
            "package `bad`: the Heka root ROOT/bad/../outside lies outside the package at ROOT/bad",
        ),
        (
            "root = \"file.hk\"",
            Some("bad/file.hk"),
            "package `bad`: the Heka root ROOT/bad/file.hk is not a directory",
        ),
        (
            "rot = \"hk\"",
            None,
            "package `bad`: `[package.metadata.heka]`: unknown field `rot`, \
             expected one of `root`, `out`, `instance`",
        ),
    ];

    let failures: Vec<String> = cases
        .iter()
        .filter_map(|&(table, file, expected)| {
            let manifest = package(
                "bad",
                &format!("\n[package.metadata.heka]\n{table}\n\n[workspace]\n"),
            );

            let mut files = vec![
                ("bad/Cargo.toml", manifest.as_str()),
                ("bad/src/lib.rs", ""),
            ];
            files.extend(file.map(|path| (path, "")));

            let (_dir, base) = scratch(&files);

            lock(&base.join("bad/Cargo.toml"));

            let got = Project::discover(&base.join("bad/Cargo.toml"))
                .unwrap_err()
                .message
                .replace(base.to_str().unwrap(), "ROOT");

            (!got.starts_with(expected))
                .then(|| format!("{table}\n    want: {expected}\n    got:  {got}"))
        })
        .collect();

    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

#[test]
fn discover_scopes_requires_to_declared_dependencies() {
    let app = package(
        "app",
        "\n[dependencies]\nlib = { path = \"../lib\" }\n\n\
         [dev-dependencies]\nfix = { path = \"../fix\" }\n",
    );

    let lib = package("lib", "\n[dependencies]\nbase = { path = \"../base\" }\n");

    let (_dir, base) = scratch(&[
        (
            "Cargo.toml",
            "[workspace]\nmembers = [\"app\", \"base\", \"fix\", \"lib\", \"sib\"]\n\
             resolver = \"3\"\n",
        ),
        ("app/Cargo.toml", &app),
        ("app/src/lib.rs", ""),
        (
            "app/hk/app/main.hk",
            "(ns app.main (:require [lib.core :as c]))\n(defn f [x] (c/twice x))",
        ),
        (
            "app/hk/app/dev.hk",
            "(ns app.dev (:require [fix.data]))\nfix.data/v",
        ),
        ("lib/Cargo.toml", &lib),
        ("lib/src/lib.rs", ""),
        (
            "lib/hk/lib/core.hk",
            "(ns lib.core (:require [base.util :as u]))\n(defn twice [x] (u/double x))",
        ),
        ("base/Cargo.toml", &package("base", "")),
        ("base/src/lib.rs", ""),
        (
            "base/hk/base/util.hk",
            "(ns base.util)\n(defn double [x] (* 2 x))",
        ),
        ("fix/Cargo.toml", &package("fix", "")),
        ("fix/src/lib.rs", ""),
        ("fix/hk/fix/data.hk", "(ns fix.data)\n(def v 5)"),
        ("sib/Cargo.toml", &package("sib", "")),
        ("sib/src/lib.rs", ""),
        ("sib/hk/lib/core.hk", "(ns lib.core)\n(defn twice [x] 0)"),
        ("sib/hk/sib/x.hk", "(ns sib.x)\n(def v 1)"),
    ]);

    lock(&base.join("Cargo.toml"));

    let project = Project::discover(&base.join("app/Cargo.toml"))
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.message));

    let roots = ["app/hk", "base/hk", "fix/hk", "lib/hk"].map(|root| base.join(root));

    assert_eq!(project.roots(), roots.as_slice());

    let failures = outcomes(
        &project,
        &base,
        &[
            ("(ns t (:require [app.main :as m]))\n(m/f 3)", "6"),
            ("(ns t (:require [fix.data]))\nfix.data/v", "5"),
            (
                "(ns t (:require [base.util]))",
                "test.hk:1:17: error: namespace `base.util` is in package `base`, \
                 which package `app` does not depend on\n",
            ),
            (
                "(ns t (:require [sib.x]))",
                "test.hk:1:17: error: namespace `sib.x` needs sib/x.hk under a Heka root, \
                 and none holds it: ROOT/app/hk, ROOT/fix/hk, ROOT/lib/hk\n",
            ),
            (
                "(ns t (:require [app.dev]))",
                "ROOT/app/hk/app/dev.hk:1:23: error: namespace `fix.data` is in package \
                 `fix`, a dev-dependency only an entry outside every Heka root may require\n",
            ),
        ],
    );

    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

#[test]
fn virtual_manifest_entry_sees_every_member() {
    let (_dir, base) = scratch(&[
        (
            "Cargo.toml",
            "[workspace]\nmembers = [\"a\", \"b\"]\nresolver = \"3\"\n",
        ),
        ("a/Cargo.toml", &package("a", "")),
        ("a/src/lib.rs", ""),
        ("a/hk/a/x.hk", "(ns a.x)\n(def v 1)"),
        ("b/Cargo.toml", &package("b", "")),
        ("b/src/lib.rs", ""),
        ("b/hk/b/y.hk", "(ns b.y)\n(def v 2)"),
        ("b/hk/b/z.hk", "(ns b.z (:require [a.x]))\na.x/v"),
    ]);

    lock(&base.join("Cargo.toml"));

    let project = Project::discover(&base.join("Cargo.toml"))
        .unwrap_or_else(|diagnostic| panic!("{}", diagnostic.message));

    let failures = outcomes(
        &project,
        &base,
        &[
            ("(ns t (:require [a.x] [b.y]))\n[a.x/v b.y/v]", "[1 2]"),
            (
                "(ns t (:require [b.z]))",
                "ROOT/b/hk/b/z.hk:1:19: error: namespace `a.x` is in package `a`, \
                 which package `b` does not depend on\n",
            ),
        ],
    );

    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

#[test]
fn discover_leaves_missing_lockfile_unwritten() {
    let manifest = package("solo", "\n[workspace]\n");

    let (_dir, base) = scratch(&[("solo/Cargo.toml", &manifest), ("solo/src/lib.rs", "")]);

    let error = Project::discover(&base.join("solo/Cargo.toml")).unwrap_err();

    assert!(error.message.contains("--locked"));
    assert!(!base.join("solo/Cargo.lock").exists());
}

#[test]
fn reloaded_entry_closing_cycle_rejected() {
    let (_dir, base) = scratch(&[("a.hk", "(ns a (:require [e]))")]);
    let project = Project::new(&[&base]).unwrap();

    let mut interp = Interpreter::new(Limits::default()).unwrap();
    let mut sources = SourceMap::default();

    assert_eq!(
        outcome(&project, &mut interp, &mut sources, "(ns e)"),
        "nil"
    );

    let rendered = outcome(&project, &mut interp, &mut sources, "(ns e (:require [a]))")
        .replace(base.to_str().unwrap(), "ROOT");

    assert_eq!(
        rendered,
        "ROOT/a.hk:1:17: error: require cycle: `e` -> `a` -> `e`\n\
         test.hk:1:17: note: `a` is required here\n"
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]

    #[test]
    fn merkle_roots_match_blake3_parent_chaining(
        leaf in prop::array::uniform8(any::<u32>()),
        path in prop::collection::vec((any::<bool>(), prop::array::uniform8(any::<u32>())), 0..=4),
    ) {
        prop_assert_eq!(merkle_root(&leaf, &path), reference_root(&leaf, &path));
    }
}

#[test]
fn discover_reads_instances() {
    let manifest = package(
        "app",
        "\n[package.metadata.heka]\nout = \"gen\"\n\n\
         [[package.metadata.heka.instance]]\nname = \"fib_10\"\n\
         circuit = \"app.fib/fib\"\nstatics = [\"10\"]\n\n\
         [[package.metadata.heka.instance]]\nname = \"bare\"\ncircuit = \"app.fib/fib\"\n\n\
         [[package.metadata.heka.instance]]\nname = \"fib_file\"\ncircuit = \"app.fib/fib\"\n\
         statics = [{ file = \"./statics/ten.hkd\" }]\n\n\
         [workspace]\n",
    );

    let (_dir, base) = scratch(&[
        ("app/Cargo.toml", manifest.as_str()),
        ("app/src/lib.rs", ""),
    ]);

    lock(&base.join("app/Cargo.toml"));

    let project = Project::discover(&base.join("app/Cargo.toml")).unwrap();
    let target = project.target().unwrap();

    assert_eq!(target.dir(), base.join("app"));
    assert_eq!(target.out(), base.join("app/gen"));
    assert_eq!(target.edition(), "2024");

    let instances: Vec<(&str, &str, &[Static])> = target
        .instances()
        .iter()
        .map(|instance| {
            (
                instance.name.as_str(),
                instance.circuit.as_str(),
                instance.statics.as_slice(),
            )
        })
        .collect();

    let file = Static::File {
        file: String::from("./statics/ten.hkd"),
    };

    assert_eq!(
        instances,
        [
            (
                "fib_10",
                "app.fib/fib",
                &[Static::Source(String::from("10"))][..]
            ),
            ("bare", "app.fib/fib", &[][..]),
            ("fib_file", "app.fib/fib", &[file][..]),
        ]
    );
}

#[test]
fn discover_refuses_bad_instances() {
    let cases = [
        (
            "name = \"Fib\"\ncircuit = \"a/b\"",
            "package `bad`: instance `Fib` is no lowercase Rust identifier",
        ),
        (
            "name = \"type\"\ncircuit = \"a/b\"",
            "package `bad`: instance `type` is no lowercase Rust identifier",
        ),
        (
            "name = \"fib\"\ncircuit = \"a/b\"\n\n\
             [[package.metadata.heka.instance]]\nname = \"fib\"\ncircuit = \"a/c\"",
            "package `bad`: instance `fib` is listed twice",
        ),
        (
            "name = \"fib\"\ncircuit = \"a/b\"\nseed = 1",
            "package `bad`: `[package.metadata.heka]`: unknown field `seed`",
        ),
        (
            "name = \"fib\"\ncircuit = \"a/b\"\nstatics = [{ file = \"/shapes/fib.hkd\" }]",
            "package `bad`: instance `fib`: static file /shapes/fib.hkd names no `.hkd` file \
             inside the package",
        ),
        (
            "name = \"fib\"\ncircuit = \"a/b\"\nstatics = [{ file = \"shapes/../../fib.hkd\" }]",
            "package `bad`: instance `fib`: static file shapes/../../fib.hkd names no `.hkd` file \
             inside the package",
        ),
        (
            "name = \"fib\"\ncircuit = \"a/b\"\nstatics = [{ file = \"shapes/fib.hk\" }]",
            "package `bad`: instance `fib`: static file shapes/fib.hk names no `.hkd` file inside \
             the package",
        ),
        (
            "name = \"fib\"\ncircuit = \"a/b\"\naccepted = { file = \"/vectors/fib.hkd\" }",
            "package `bad`: instance `fib`: vector file /vectors/fib.hkd names no `.hkd` file \
             inside the package",
        ),
        (
            "name = \"fib\"\ncircuit = \"a/b\"\nrefused = { file = \"vectors/../../fib.hkd\" }",
            "package `bad`: instance `fib`: vector file vectors/../../fib.hkd names no `.hkd` \
             file inside the package",
        ),
        (
            "name = \"fib\"\ncircuit = \"a/b\"\naccepted = { file = \"vectors/fib.hk\" }",
            "package `bad`: instance `fib`: vector file vectors/fib.hk names no `.hkd` file \
             inside the package",
        ),
        (
            "name = \"fib\"\ncircuit = \"a/b\"\nrefused = { file = \"fib.hkd\", blake3 = \"00\" }",
            "package `bad`: `[package.metadata.heka]`: expected vectors of Heka source or \
             `{ file = \"<path>.hkd\" }` with no other key",
        ),
        (
            "name = \"fib\"\ncircuit = \"a/b\"\nstatics = [{ file = \"fib.hkd\", blake3 = \"00\" }]",
            "package `bad`: `[package.metadata.heka]`: expected Heka source or \
             `{ file = \"<path>.hkd\" }` with no other key",
        ),
        (
            "name = \"fib\"\ncircuit = \"a/b\"\nstatics = [10]",
            "package `bad`: `[package.metadata.heka]`: expected Heka source or \
             `{ file = \"<path>.hkd\" }` with no other key",
        ),
    ];

    let failures: Vec<String> = cases
        .iter()
        .filter_map(|&(table, expected)| {
            let manifest = package(
                "bad",
                &format!("\n[[package.metadata.heka.instance]]\n{table}\n\n[workspace]\n"),
            );

            let (_dir, base) = scratch(&[
                ("bad/Cargo.toml", manifest.as_str()),
                ("bad/src/lib.rs", ""),
            ]);

            lock(&base.join("bad/Cargo.toml"));

            let got = Project::discover(&base.join("bad/Cargo.toml"))
                .unwrap_err()
                .message;

            (!got.starts_with(expected))
                .then(|| format!("{table}\n    want: {expected}\n    got:  {got}"))
        })
        .collect();

    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

#[test]
fn discover_confines_out() {
    for out in ["../elsewhere", "/tmp/heka", "", "."] {
        let manifest = package(
            "bad",
            &format!(
                "\n[package.metadata.heka]\nout = \"{out}\"\n\n\
                 [[package.metadata.heka.instance]]\nname = \"fib\"\ncircuit = \"a/b\"\n\n\
                 [workspace]\n"
            ),
        );

        let (_dir, base) = scratch(&[
            ("bad/Cargo.toml", manifest.as_str()),
            ("bad/src/lib.rs", ""),
        ]);

        lock(&base.join("bad/Cargo.toml"));

        let got = Project::discover(&base.join("bad/Cargo.toml"))
            .unwrap_err()
            .message;

        assert_eq!(
            got,
            format!("package `bad`: `out` {out} names no directory inside the package")
        );
    }
}

#[test]
fn file_static_loads() {
    let manifest = package(
        "app",
        "\n[[package.metadata.heka.instance]]\nname = \"inline\"\ncircuit = \"app.mix/mix\"\n\
         statics = [\"{:rounds 1 :steps [{:op :add :k 3}]}\"]\n\n\
         [[package.metadata.heka.instance]]\nname = \"file\"\ncircuit = \"app.mix/mix\"\n\
         statics = [{ file = \"statics/mix.hkd\" }]\n\n\
         [[package.metadata.heka.instance]]\nname = \"mixed\"\ncircuit = \"app.pair/pair\"\n\
         statics = [\"7\", { file = \"statics/three.hkd\" }]\n\n\
         [[package.metadata.heka.instance]]\nname = \"broken\"\ncircuit = \"app.mix/mix\"\n\
         statics = [{ file = \"statics/broken.hkd\" }]\n\n\
         [[package.metadata.heka.instance]]\nname = \"missing\"\ncircuit = \"app.mix/mix\"\n\
         statics = [{ file = \"statics/missing.hkd\" }]\n\n[workspace]\n",
    );

    let schedule = ";; one round of one step\n{:rounds 1 :steps [{:op :add :k 3}]}\n";

    let (_dir, base) = scratch(&[
        ("app/Cargo.toml", manifest.as_str()),
        ("app/src/lib.rs", ""),
        ("app/hk/app/mix.hk", MIX),
        (
            "app/hk/app/pair.hk",
            "(ns app.pair)\n\n(defcircuit pair [^:static a ^:static b ^:secret ^u32 x]\n  \
             (publish (+% x (as u32 (- a b)))))\n",
        ),
        ("app/statics/mix.hkd", schedule),
        ("app/statics/three.hkd", "3\n"),
        (
            "app/statics/broken.hkd",
            ";; rounds of a keyword\n{:rounds (inc :one)}\n",
        ),
    ]);

    lock(&base.join("app/Cargo.toml"));

    let project = Project::discover(&base.join("app/Cargo.toml")).unwrap();

    let inline = loaded(&project, "inline").unwrap();
    let file = loaded(&project, "file").unwrap();

    assert_eq!(file[0].0, inline[0].0);
    assert_eq!(inline[0].1, None);
    assert_eq!(
        file[0].1,
        Some((
            String::from("statics/mix.hkd"),
            blake3::hash(schedule.as_bytes())
        ))
    );
    assert_eq!(
        loaded(&project, "mixed").unwrap(),
        [
            (String::from("7"), None),
            (
                String::from("3"),
                Some((String::from("statics/three.hkd"), blake3::hash(b"3\n")))
            ),
        ]
    );

    let broken = loaded(&project, "broken")
        .unwrap_err()
        .replace(base.to_str().unwrap(), "ROOT");
    let missing = loaded(&project, "missing").unwrap_err();

    assert!(
        broken.starts_with("ROOT/app/statics/broken.hkd:2:"),
        "{broken}"
    );
    assert!(
        missing.starts_with("error: cannot read static file statics/missing.hkd: "),
        "{missing}"
    );
}

#[cfg(unix)]
#[test]
fn file_static_symlinks() {
    use std::os::unix::fs::symlink;

    let manifest = package(
        "app",
        "\n[[package.metadata.heka.instance]]\nname = \"escape\"\ncircuit = \"app.mix/mix\"\n\
         statics = [{ file = \"statics/escape.hkd\" }]\n\n\
         [[package.metadata.heka.instance]]\nname = \"module\"\ncircuit = \"app.mix/mix\"\n\
         statics = [{ file = \"statics/module.hkd\" }]\n\n[workspace]\n",
    );

    let (_dir, base) = scratch(&[
        ("app/Cargo.toml", manifest.as_str()),
        ("app/src/lib.rs", ""),
        ("app/hk/app/mix.hk", MIX),
        ("outside.hkd", "{:rounds 1 :steps []}\n"),
    ]);

    fs::create_dir_all(base.join("app/statics")).unwrap();
    symlink(
        base.join("outside.hkd"),
        base.join("app/statics/escape.hkd"),
    )
    .unwrap();
    symlink(
        base.join("app/hk/app/mix.hk"),
        base.join("app/statics/module.hkd"),
    )
    .unwrap();

    lock(&base.join("app/Cargo.toml"));

    let project = Project::discover(&base.join("app/Cargo.toml")).unwrap();

    let escape = loaded(&project, "escape")
        .unwrap_err()
        .replace(base.to_str().unwrap(), "ROOT");
    let module = loaded(&project, "module")
        .unwrap_err()
        .replace(base.to_str().unwrap(), "ROOT");

    assert_eq!(
        escape,
        "error: static file statics/escape.hkd leaves the package at ROOT/app\n"
    );
    assert_eq!(
        module,
        "error: static file statics/module.hkd resolves to ROOT/app/hk/app/mix.hk, \
         which is no `.hkd` file\n"
    );
}
