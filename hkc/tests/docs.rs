// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Runs the Heka of every page under `docs/`, a page's blocks in
//! order in one interpreter. In a `clojure` block, `;=> v` after
//! forms asks them to print `v` and `;! m` to be refused with `m`,
//! positions dropped. `;; run (circuit args)` runs a circuit on its
//! arguments against the `;=>` or `;!` lines after it, a `;!` line
//! matching a refusal of the run or of compiling the circuit, then
//! proves and verifies it in both modes. A `toml` block's instances
//! run the same way, and its dependency tables match the suite
//! manifest's but for paths. Every line of a `text report` block
//! appears in order in the report of the circuit proved last.
//! Lines of `text constraints` blocks do the same in its constraints.
//! The repository's README.md runs as one more of these pages.

use std::fmt::Display;
use std::fs;
use std::mem;
use std::path::{Path, PathBuf};

use hekate_core::config::Config;
use hekate_math::Block256;
use hekate_testkit::verdict::assert_verifies;
use hkc::eval::assembly::Assembly;
use hkc::eval::value::Value;
use hkc::eval::{Interpreter, Limits, RunError};
use hkc::source::SourceMap;

const DOCS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../docs");
const README: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../README.md");
const STD: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../heka-std/hk");
const SUITE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/programs/Cargo.toml");

/// One page's interpreter, the namespace its forms
/// continue in and the circuit it proved last.
struct Page {
    name: String,
    sources: SourceMap,
    interp: Interpreter,
    ns: Option<Namespace>,
    proved: Option<Assembly>,
}

impl Page {
    fn new(path: &Path) -> Self {
        let mut page = Self {
            name: path.file_name().unwrap().to_string_lossy().into_owned(),
            sources: SourceMap::default(),
            interp: Interpreter::new(Limits::default()).unwrap(),
            ns: None,
            proved: None,
        };

        let root = Path::new(STD);
        for file in heka_files(root) {
            let name = file.strip_prefix(root).unwrap().to_string_lossy();
            let text = fs::read_to_string(&file).unwrap();

            if let Err(diagnostic) = page.load_text(&name, &text) {
                panic!("{diagnostic}");
            }
        }

        page
    }

    fn check(&mut self, text: &str) {
        let mut lines = text.lines().enumerate();
        while let Some((at, line)) = lines.next() {
            let Some(info) = line.trim_start().strip_prefix("```") else {
                continue;
            };

            let mut body = Vec::new();
            let mut closed = false;

            for (index, line) in lines.by_ref() {
                if line.trim_start().starts_with("```") {
                    closed = true;
                    break;
                }

                body.push((index + 1, line));
            }

            if !closed {
                self.fail(at + 1, "code fence that never closes");
            }

            match info.trim() {
                "clojure" => self.heka(&body),
                "toml" => self.manifest(at + 1, &body),
                "text report" => {
                    self.excerpt(&body, |assembly| assembly.report(&self.interp).to_string())
                }
                "text constraints" => self.excerpt(&body, |assembly| {
                    assembly.formulas(&self.interp).unwrap().to_string()
                }),
                _ => {}
            }
        }
    }

    fn heka(&mut self, body: &[(usize, &str)]) {
        for item in items(body) {
            match item.run {
                Some(call) => self.run(&item, call),
                None => self.forms(&item),
            }
        }
    }

    fn forms(&mut self, item: &Item<'_>) {
        let loaded = self.load(&item.code, item.line);
        match (loaded, item.refusal.is_empty()) {
            (Ok(value), true) => self.printed(item, &value),
            (Err(diagnostic), false) => self.refused(item, &diagnostic),
            (Ok(_), false) => self.fail(item.line, "runs where the page expects a refusal"),
            (Err(diagnostic), true) => self.fail(item.line, diagnostic),
        }
    }

    fn run(&mut self, item: &Item<'_>, call: &str) {
        let Some(inner) = call
            .strip_prefix('(')
            .and_then(|call| call.strip_suffix(')'))
        else {
            self.fail(item.line, "a run names its call in parentheses");
        };

        let (name, args) = inner.split_once(' ').unwrap_or((inner, ""));
        let name = match (name.contains('/'), &self.ns) {
            (false, Some(ns)) => format!("{}/{name}", ns.name),
            _ => name.to_owned(),
        };

        let inputs = match self.load(&format!("[{args}]"), item.line) {
            Ok(value) => value.items().unwrap().to_vec(),
            Err(diagnostic) => self.fail(item.line, diagnostic),
        };

        self.prove(item, &name, &[], &inputs);
    }

    fn manifest(&mut self, line: usize, body: &[(usize, &str)]) {
        let text: String = body.iter().map(|(_, text)| format!("{text}\n")).collect();
        let table: toml::Table = match text.parse() {
            Ok(table) => table,
            Err(error) => self.fail(line, error),
        };

        self.dependencies(line, &table);
        self.instances(line, &table);
    }

    fn dependencies(&self, line: usize, table: &toml::Table) {
        let suite: toml::Table = fs::read_to_string(SUITE).unwrap().parse().unwrap();
        for key in ["dependencies", "dev-dependencies"] {
            let Some(listed) = table.get(key) else {
                continue;
            };

            if Some(unpathed(listed)) != suite.get(key).map(unpathed) {
                self.fail(line, format!("[{key}] differs from {SUITE}"));
            }
        }
    }

    fn instances(&mut self, line: usize, table: &toml::Table) {
        let instances = table
            .get("package")
            .and_then(|package| package.get("metadata"))
            .and_then(|metadata| metadata.get("heka"))
            .and_then(|heka| heka.get("instance"))
            .and_then(toml::Value::as_array);

        let item = Item::new(line, None);
        for instance in instances.into_iter().flatten() {
            let Some(circuit) = instance.get("circuit").and_then(toml::Value::as_str) else {
                self.fail(line, "an instance names its circuit");
            };

            let statics = self.values(line, instance.get("statics"));

            for vector in self.vectors(line, instance, "accepted") {
                let inputs = self.values(line, Some(vector));
                self.prove(&item, circuit, &statics, &inputs);
            }

            for vector in self.vectors(line, instance, "refused") {
                let inputs = self.values(line, Some(vector));
                match self.interp.run(circuit, &statics, &inputs) {
                    Err(RunError::Assertion { .. }) => {}
                    Err(RunError::Error(diagnostic)) => {
                        self.fail(line, diagnostic.display(&self.sources))
                    }
                    Ok(_) => self.fail(line, "evaluator accepts a vector the page refuses"),
                }
            }
        }
    }

    fn excerpt(&self, body: &[(usize, &str)], print: impl FnOnce(&Assembly) -> String) {
        let Some(&(first, _)) = body.first() else {
            return;
        };

        let Some(assembly) = &self.proved else {
            self.fail(first, "excerpt follows no circuit the page proves");
        };

        let whole = print(assembly);

        let mut rest = whole.as_str();
        for &(line, text) in body.iter().filter(|(_, text)| !text.trim().is_empty()) {
            match rest.find(text) {
                Some(at) => rest = &rest[at + text.len()..],
                None => self.fail(line, format!("the circuit prints\n{whole}")),
            }
        }
    }

    fn prove(&mut self, item: &Item<'_>, name: &str, statics: &[Value], inputs: &[Value]) {
        match (
            self.interp.run(name, statics, inputs),
            item.refusal.is_empty(),
        ) {
            (Ok(run), true) => self.published(item, &run.published),
            (Ok(_), false) => {}
            (Err(RunError::Assertion { diagnostic, .. } | RunError::Error(diagnostic)), false) => {
                let shown = diagnostic.display(&self.sources).to_string();
                return self.refused(item, &shown);
            }
            (Err(RunError::Assertion { diagnostic, .. } | RunError::Error(diagnostic)), true) => {
                self.fail(item.line, diagnostic.display(&self.sources))
            }
        }

        let assembly = match (
            self.interp.assemble(&self.sources, name, statics),
            item.refusal.is_empty(),
        ) {
            (Ok(assembly), true) => assembly,
            (Err(diagnostic), false) => {
                let shown = diagnostic.display(&self.sources).to_string();
                return self.refused(item, &shown);
            }
            (Ok(_), false) => self.fail(item.line, "compiles where the page expects a refusal"),
            (Err(diagnostic), true) => self.fail(item.line, diagnostic.display(&self.sources)),
        };

        let program = assembly.build::<Block256>(&self.interp).unwrap();
        let (instance, witness) = match assembly.witness::<Block256>(&mut self.interp, inputs) {
            Ok(statement) => statement,
            Err(diagnostic) => self.fail(item.line, diagnostic.display(&self.sources)),
        };

        assert_verifies(&program, (&instance, &witness), &config());

        self.proved = Some(assembly);
    }

    fn printed(&self, item: &Item<'_>, value: &Value) {
        match item.values.as_slice() {
            [] => {}
            [expected] => {
                let printed = self.interp.print(value).unwrap();

                if printed != *expected {
                    self.fail(item.line, format!("prints {printed}"));
                }
            }
            _ => self.fail(item.line, "forms print one value"),
        }
    }

    fn published(&self, item: &Item<'_>, published: &[Value]) {
        if item.values.is_empty() {
            return;
        }

        let printed: Vec<String> = published
            .iter()
            .map(|value| self.interp.print(value).unwrap())
            .collect();

        if printed != item.values {
            self.fail(item.line, format!("publishes\n{}", printed.join("\n")));
        }
    }

    fn refused(&self, item: &Item<'_>, diagnostic: &str) {
        let message: Vec<&str> = diagnostic.lines().map(unplaced).collect();

        if message != item.refusal {
            self.fail(
                item.line,
                format!("is refused with\n{}", message.join("\n")),
            );
        }
    }

    fn vectors<'t>(&self, line: usize, instance: &'t toml::Value, key: &str) -> &'t [toml::Value] {
        match instance.get(key) {
            None => &[],
            Some(toml::Value::Array(vectors)) => vectors,
            Some(_) => self.fail(
                line,
                format!("an instance lists its `{key}` vectors inline"),
            ),
        }
    }

    fn values(&mut self, line: usize, array: Option<&toml::Value>) -> Vec<Value> {
        let Some(array) = array else {
            return Vec::new();
        };

        let Some(texts) = array.as_array() else {
            self.fail(line, "an instance lists its values as strings");
        };

        let mut values = Vec::with_capacity(texts.len());
        for text in texts {
            let Some(text) = text.as_str() else {
                self.fail(line, "an instance lists its values as strings");
            };

            match self.load_text(&format!("{}@{line}", self.name), text) {
                Ok(value) => values.push(value),
                Err(diagnostic) => self.fail(line, diagnostic),
            }
        }

        values
    }

    fn load(&mut self, code: &str, line: usize) -> Result<Value, String> {
        let text = match (Namespace::read(code), &self.ns) {
            (Some(ns), _) => {
                self.ns = Some(ns);

                code.to_owned()
            }
            (None, Some(ns)) => format!("{}\n{code}", ns.form),
            (None, None) => code.to_owned(),
        };

        self.load_text(&format!("{}@{line}", self.name), &text)
    }

    fn load_text(&mut self, name: &str, text: &str) -> Result<Value, String> {
        let file = self
            .sources
            .load(name, text.as_bytes().to_vec())
            .map_err(|diagnostic| diagnostic.display(&self.sources).to_string())?;

        self.interp
            .load(&self.sources, file)
            .map_err(|diagnostic| diagnostic.display(&self.sources).to_string())
    }

    fn fail(&self, line: usize, message: impl Display) -> ! {
        panic!("{}:{line}: {message}", self.name)
    }
}

/// The `ns` form a page's later forms load under, and its name.
struct Namespace {
    form: String,
    name: String,
}

impl Namespace {
    fn read(code: &str) -> Option<Self> {
        let code = code.trim_start();
        let rest = code.strip_prefix("(ns ")?;
        let name = rest.split([' ', '\n', ')']).next()?.to_owned();

        let mut depth = 0usize;

        let end = code.char_indices().find_map(|(at, c)| {
            match c {
                '(' => depth += 1,
                ')' => depth -= 1,
                _ => return None,
            }

            (depth == 0).then_some(at + 1)
        })?;

        Some(Self {
            form: code[..end].to_owned(),
            name,
        })
    }
}

/// Forms or a run, and the lines after it that state what it gives.
struct Item<'a> {
    line: usize,
    run: Option<&'a str>,
    code: String,
    values: Vec<&'a str>,
    refusal: Vec<&'a str>,
}

impl<'a> Item<'a> {
    fn new(line: usize, run: Option<&'a str>) -> Self {
        Self {
            line,
            run,
            code: String::new(),
            values: Vec::new(),
            refusal: Vec::new(),
        }
    }

    fn expects(&self) -> bool {
        !self.values.is_empty() || !self.refusal.is_empty()
    }

    fn is_empty(&self) -> bool {
        self.run.is_none() && self.code.trim().is_empty() && !self.expects()
    }
}

/// One line of a Heka block, read for what it asks.
enum Line<'a> {
    Run(&'a str),
    Value(&'a str),
    Refusal(&'a str),
    Code(&'a str),
}

impl<'a> Line<'a> {
    fn read(text: &'a str) -> Self {
        if let Some(call) = text.strip_prefix(";; run ") {
            return Self::Run(call);
        }

        if let Some(value) = text.strip_prefix(";=> ") {
            return Self::Value(value);
        }

        if let Some(message) = text.strip_prefix(";! ") {
            return Self::Refusal(message);
        }

        Self::Code(text)
    }
}

fn items<'a>(body: &[(usize, &'a str)]) -> Vec<Item<'a>> {
    let first = body.first().map_or(0, |&(line, _)| line);

    let mut items = Vec::new();
    let mut current = Item::new(first, None);

    for &(line, text) in body {
        match Line::read(text) {
            Line::Run(call) => items.push(mem::replace(&mut current, Item::new(line, Some(call)))),
            Line::Value(value) => current.values.push(value),
            Line::Refusal(message) => current.refusal.push(message),
            Line::Code(code) => {
                if current.run.is_some() || current.expects() {
                    items.push(mem::replace(&mut current, Item::new(line, None)));
                }

                current.code.push_str(code);
                current.code.push('\n');
            }
        }
    }

    items.push(current);
    items.retain(|item| !item.is_empty());

    items
}

fn pages() -> Vec<PathBuf> {
    let mut pages: Vec<PathBuf> = fs::read_dir(DOCS)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "md"))
        .collect();

    pages.sort();
    pages.push(PathBuf::from(README));

    pages
}

fn heka_files(root: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut pending = vec![root.to_path_buf()];

    while let Some(dir) = pending.pop() {
        for entry in fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            match (
                path.is_dir(),
                path.extension().is_some_and(|ext| ext == "hk"),
            ) {
                (true, _) => pending.push(path),
                (false, true) => files.push(path),
                (false, false) => {}
            }
        }
    }

    files.sort();

    files
}

/// Drops the `file:line:col: ` a diagnostic line opens with.
fn unplaced(line: &str) -> &str {
    let mut parts = line.splitn(4, ':');
    match (parts.next(), parts.next(), parts.next(), parts.next()) {
        (Some(_), Some(row), Some(column), Some(rest)) if numeric(row) && numeric(column) => {
            rest.trim_start()
        }
        _ => line,
    }
}

fn numeric(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit())
}

fn unpathed(dependencies: &toml::Value) -> toml::Value {
    let mut dependencies = dependencies.clone();
    if let Some(entries) = dependencies.as_table_mut() {
        for entry in entries
            .iter_mut()
            .filter_map(|(_, entry)| entry.as_table_mut())
        {
            entry.remove("path");
        }
    }

    dependencies
}

fn config() -> Config {
    Config {
        num_queries: 2,
        fold_arity_log: 1,
        early_stop_vars: 1,
        ..Config::dev()
    }
}

#[test]
fn pages_run() {
    for path in pages() {
        let text = fs::read_to_string(&path).unwrap();
        Page::new(&path).check(&text);
    }
}
