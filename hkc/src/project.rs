// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::collections::HashMap;
use std::env;
use std::ffi::OsString;
use std::fmt;
use std::fs;
use std::io::{self, ErrorKind};
use std::iter;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

use serde::Deserialize;

use crate::diag::Diagnostic;
use crate::eval::Interpreter;
use crate::eval::value::Value;
use crate::source::{FileId, SourceMap, Span};
use crate::syntax::forest::{Forest, Sym};
use crate::syntax::header::{CORE, Require, header};
use crate::syntax::reader::read_first;

/// Names a package's Heka directory when its manifest declares none.
const DEFAULT_ROOT: &str = "hk";

/// Names the directory `hkc build` writes into when the manifest declares none.
const DEFAULT_OUT: &str = "src/heka";

/// Names Rust's keywords and reserved words,
/// which no name that `hkc build` emits takes bare.
pub(crate) const KEYWORDS: [&str; 51] = [
    "abstract", "as", "async", "await", "become", "box", "break", "const", "continue", "crate",
    "do", "dyn", "else", "enum", "extern", "false", "final", "fn", "for", "gen", "if", "impl",
    "in", "let", "loop", "macro", "match", "mod", "move", "mut", "override", "priv", "pub", "ref",
    "return", "self", "static", "struct", "super", "trait", "true", "try", "type", "typeof",
    "unsafe", "unsized", "use", "virtual", "where", "while", "yield",
];

/// Static argument of instance, Heka source written in
/// the manifest or held in `.hkd` file of the package.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(
    untagged,
    deny_unknown_fields,
    expecting = "expected Heka source or `{ file = \"<path>.hkd\" }` with no other key"
)]
pub enum Static {
    /// Heka source written in the manifest.
    Source(String),

    /// Path of `.hkd` file of Heka source, relative to the package.
    File { file: String },
}

impl fmt::Display for Static {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Source(text) => f.write_str(text),
            Self::File { file } => write!(f, "{{ file = {} }}", crate::emit::quoted(file)),
        }
    }
}

/// Vectors an instance lists under one key of its manifest.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(
    untagged,
    deny_unknown_fields,
    expecting = "expected vectors of Heka source or `{ file = \"<path>.hkd\" }` with no other key"
)]
pub enum Listed {
    /// Per vector, one Heka source per non-static parameter.
    Sources(Vec<Vec<String>>),

    /// Package-relative `.hkd` file that evaluates to a vector of vectors.
    File { file: String },
}

impl Default for Listed {
    fn default() -> Self {
        Self::Sources(Vec::new())
    }
}

/// One vector of a circuit's inputs, as evaluated.
#[derive(Debug)]
pub struct Vector {
    /// Names the vector in messages, by its quoted sources or its file and index.
    pub data: String,

    /// Values of its inputs, in parameter order.
    pub inputs: Vec<Value>,
}

/// Static argument as evaluated, beside the path of its file
/// and the blake3 digest of the bytes it was evaluated from.
#[derive(Debug)]
pub struct Loaded {
    /// Value the static evaluates to.
    pub value: Value,

    /// Path and digest of its file, none for source in the manifest.
    pub file: Option<(String, blake3::Hash)>,
}

/// The Heka roots a project's namespaces resolve under,
/// with the package that owns each root.
#[derive(Debug)]
pub struct Project {
    roots: Vec<PathBuf>,
    owners: Vec<usize>,
    members: Vec<Member>,
    main: usize,
    dev: Vec<usize>,
    target: Option<Target>,
}

impl Project {
    /// Builds a project over the directories `roots`.
    pub fn new<P: AsRef<Path>>(roots: &[P]) -> Result<Self, Diagnostic> {
        let mut canonical = Vec::with_capacity(roots.len());
        for root in roots {
            let root =
                directory(root.as_ref()).map_err(|message| Diagnostic::error(None, message))?;
            canonical.push(root);
        }

        canonical.sort();
        canonical.dedup();

        Ok(Self {
            owners: vec![0; canonical.len()],
            roots: canonical,
            members: vec![Member {
                name: None,
                sees: vec![0],
            }],
            main: 0,
            dev: Vec::new(),
            target: None,
        })
    }

    /// Finds the Heka roots of the packages `manifest` depends on, its
    /// dev-dependencies included, or of every member of a virtual one.
    pub fn discover(manifest: &Path) -> Result<Self, Diagnostic> {
        let Metadata {
            packages,
            workspace_members,
            resolve,
            target_directory,
        } = metadata(manifest)?;

        let index: HashMap<&str, usize> = packages
            .iter()
            .enumerate()
            .map(|(at, package)| (package.id.as_str(), at))
            .collect();

        let edges: HashMap<&str, &[NodeDep]> = resolve
            .nodes
            .iter()
            .map(|node| (node.id.as_str(), node.deps.as_slice()))
            .collect();

        let deps = |package: usize, dev: bool| -> Vec<usize> {
            edges
                .get(packages[package].id.as_str())
                .into_iter()
                .flat_map(|deps| deps.iter())
                .filter(|dep| {
                    dep.dep_kinds
                        .iter()
                        .any(|kind| (kind.kind.as_deref() == Some("dev")) == dev)
                })
                .filter_map(|dep| index.get(dep.pkg.as_str()).copied())
                .collect()
        };

        let root = resolve
            .root
            .as_deref()
            .and_then(|id| index.get(id).copied());

        let start: Vec<usize> = match root {
            Some(root) => vec![root],
            None => workspace_members
                .iter()
                .filter_map(|id| index.get(id.as_str()).copied())
                .collect(),
        };

        let dev = root.map(|root| deps(root, true)).unwrap_or_default();

        let mut member_of = HashMap::new();
        let mut reached = Vec::new();
        let mut stack: Vec<usize> = start.iter().chain(&dev).rev().copied().collect();

        while let Some(package) = stack.pop() {
            if member_of.contains_key(&package) {
                continue;
            }

            member_of.insert(package, reached.len());
            reached.push(package);
            stack.extend(deps(package, false).into_iter().rev());
        }

        let mut found = Vec::new();
        let mut members = Vec::with_capacity(reached.len() + 1);

        for (at, &package) in reached.iter().enumerate() {
            if let Some(path) = package_root(&packages[package])? {
                found.push((path, at));
            }

            let sees = iter::once(at)
                .chain(deps(package, false).iter().map(|dep| member_of[dep]))
                .collect();

            members.push(Member {
                name: Some(packages[package].name.clone()),
                sees,
            });
        }

        let main = match root {
            Some(root) => member_of[&root],
            None => {
                members.push(Member {
                    name: None,
                    sees: start.iter().map(|package| member_of[package]).collect(),
                });

                members.len() - 1
            }
        };

        found.sort();

        let (roots, owners) = found.into_iter().unzip();

        let target = match root {
            Some(root) => Some(target(&packages[root], &target_directory)?),
            None => None,
        };

        Ok(Self {
            roots,
            owners,
            members,
            main,
            dev: dev.iter().map(|package| member_of[package]).collect(),
            target,
        })
    }

    /// Returns the roots, canonical and sorted.
    pub fn roots(&self) -> &[PathBuf] {
        &self.roots
    }

    /// Returns the package of the manifest, which `hkc build`
    /// writes into, none for a virtual manifest.
    pub fn target(&self) -> Option<&Target> {
        self.target.as_ref()
    }

    /// Loads `entry` after every module it requires, dependencies
    /// first. An entry outside every root requires as the manifest's
    /// package does, its dev-dependencies included.
    pub fn load(
        &self,
        interp: &mut Interpreter,
        sources: &mut SourceMap,
        entry: FileId,
    ) -> Result<Value, Diagnostic> {
        let order = self.order(interp, sources, entry)?;

        let mut last = Value::NIL;
        for file in order {
            last = interp.load(sources, file)?;
        }

        Ok(last)
    }

    /// Loads the namespace `name`, found as the manifest's
    /// package requires it, after every module it requires.
    pub fn load_namespace(
        &self,
        interp: &mut Interpreter,
        sources: &mut SourceMap,
        name: &str,
    ) -> Result<Value, Diagnostic> {
        let visible = self.visible(self.main, true);
        let (file, _) = self.locate(sources, name, self.main, &visible, None)?;

        self.load(interp, sources, file)
    }

    /// Loads the namespace of `circuit`, written `namespace/name`, then
    /// evaluates `statics` in order, each file read once and hashed.
    pub fn load_circuit(
        &self,
        interp: &mut Interpreter,
        sources: &mut SourceMap,
        circuit: &str,
        statics: &[Static],
    ) -> Result<Vec<Loaded>, Diagnostic> {
        let Some((namespace, _)) = circuit.split_once('/') else {
            return Err(Diagnostic::error(
                None,
                format!("circuit `{circuit}` needs its namespace, as `namespace/name`"),
            ));
        };

        self.load_namespace(interp, sources, namespace)?;

        let mut loaded = Vec::with_capacity(statics.len());
        for (at, entry) in statics.iter().enumerate() {
            let (id, file) = match entry {
                Static::Source(text) => {
                    let name = format!("static {}", at + 1);

                    (sources.load(&name, text.as_bytes().to_vec())?, None)
                }
                Static::File { file } => {
                    let (id, digest) = self.load_hkd(sources, file, "static file")?;

                    (id, Some((file.clone(), digest)))
                }
            };

            loaded.push(Loaded {
                value: interp.load(sources, id)?,
                file,
            });
        }

        Ok(loaded)
    }

    /// Evaluates the vectors an instance lists under `key`, each source
    /// and file after the namespaces it requires, as `load` loads an entry.
    pub fn load_vectors(
        &self,
        interp: &mut Interpreter,
        sources: &mut SourceMap,
        listed: &Listed,
        key: &str,
    ) -> Result<Vec<Vector>, Diagnostic> {
        let file = match listed {
            Listed::Sources(vectors) => {
                let mut loaded = Vec::with_capacity(vectors.len());
                for (at, vector) in vectors.iter().enumerate() {
                    let mut inputs = Vec::with_capacity(vector.len());
                    for (index, text) in vector.iter().enumerate() {
                        let name = format!("{key} vector {at}, input {index}");
                        let file = sources.load(&name, text.as_bytes().to_vec())?;

                        self.own_namespace(sources, file)?;

                        inputs.push(self.load(interp, sources, file)?);
                    }

                    let quoted: Vec<String> = vector
                        .iter()
                        .map(|text| crate::emit::quoted(text))
                        .collect();

                    loaded.push(Vector {
                        data: format!("[{}]", quoted.join(", ")),
                        inputs,
                    });
                }

                return Ok(loaded);
            }
            Listed::File { file } => file,
        };

        let (id, _) = self.load_hkd(sources, file, "vector file")?;

        self.own_namespace(sources, id)?;

        let value = self.load(interp, sources, id)?;

        let fail = |message: String| Diagnostic::error(None, message);

        let Some(vectors) = value.items() else {
            return Err(fail(format!(
                "vector file {file} evaluates to no vector of vectors"
            )));
        };

        vectors
            .iter()
            .enumerate()
            .map(|(at, vector)| match vector.items() {
                Some(inputs) => Ok(Vector {
                    data: format!("{file}, vector {at}"),
                    inputs: inputs.to_vec(),
                }),
                None => Err(fail(format!(
                    "vector {at} of vector file {file} is no vector of inputs"
                ))),
            })
            .collect()
    }

    fn load_hkd(
        &self,
        sources: &mut SourceMap,
        file: &str,
        noun: &str,
    ) -> Result<(FileId, blake3::Hash), Diagnostic> {
        let fail = |message: String| Diagnostic::error(None, message);

        let Some(target) = &self.target else {
            return Err(fail(format!("{noun} {file} names no file of a package")));
        };

        if !inside(Path::new(file)) {
            return Err(fail(format!(
                "{noun} {file} names no file inside the package"
            )));
        }

        let unreadable = |error: io::Error| fail(format!("cannot read {noun} {file}: {error}"));

        let dir = fs::canonicalize(&target.dir).map_err(unreadable)?;
        let path = fs::canonicalize(target.dir.join(file)).map_err(unreadable)?;

        if !path.starts_with(&dir) {
            return Err(fail(format!(
                "{noun} {file} leaves the package at {}",
                target.dir.display()
            )));
        }

        if path.extension().is_none_or(|ext| ext != "hkd") {
            return Err(fail(format!(
                "{noun} {file} resolves to {}, which is no `.hkd` file",
                path.display()
            )));
        }

        let text = fs::read(&path).map_err(unreadable)?;
        let digest = blake3::hash(&text);

        Ok((sources.load_module(&dir, file, text)?, digest))
    }

    /// Refuses a vector that opens the prelude's or a module's namespace,
    /// where its defs would change the code the evaluator runs.
    fn own_namespace(&self, sources: &SourceMap, file: FileId) -> Result<(), Diagnostic> {
        let mut forest = Forest::default();

        let declared = match read_first(&mut forest, sources, file)? {
            Some(first) => header(&forest, first)?,
            None => None,
        };

        let Some(declared) = declared else {
            return Ok(());
        };

        let name = forest.name(declared.name);
        let relative = module_path(name);

        let owner = self
            .roots
            .iter()
            .position(|root| root.join(&relative).is_file())
            .map(|root| self.owners[root]);

        let held = match (name == CORE, owner) {
            (true, _) => String::from("Heka's prelude"),
            (false, Some(owner)) => format!("module of {}", self.who(owner)),
            (false, None) => return Ok(()),
        };

        Err(Diagnostic::error(
            Some(declared.name_span),
            format!("vector opens a namespace of its own, and `{name}` is {held}"),
        ))
    }

    fn order(
        &self,
        interp: &Interpreter,
        sources: &mut SourceMap,
        entry: FileId,
    ) -> Result<Vec<FileId>, Diagnostic> {
        let mut forest = Forest::default();
        let mut marks = HashMap::new();
        let mut order = Vec::new();

        let (member, dev) = self.owner(sources, entry);

        let first = module(&mut forest, sources, entry, member, None)?;

        if let Some(name) = first.name {
            marks.insert(name, Mark::Open(0));
        }

        let mut path = vec![first];
        while let Some(top) = path.last_mut() {
            let Some(require) = top.requires.get(top.next).copied() else {
                let (name, file) = (top.name, top.file);

                path.pop();
                order.push(file);

                if let Some(name) = name {
                    marks.insert(name, Mark::Done);
                }

                continue;
            };

            top.next += 1;

            let member = top.member;

            match marks.get(&require.namespace) {
                Some(Mark::Done) => continue,
                Some(&Mark::Open(start)) => return Err(cycle(&forest, &path[start..], require)),
                None => {}
            }

            let name = forest.name(require.namespace);

            if name == CORE || interp.has_namespace(name) {
                continue;
            }

            let visible = self.visible(member, dev && path.len() == 1);

            let (file, owner) = self.locate(sources, name, member, &visible, Some(require.span))?;

            marks.insert(require.namespace, Mark::Open(path.len()));
            path.push(module(&mut forest, sources, file, owner, Some(require))?);
        }

        Ok(order)
    }

    fn owner(&self, sources: &SourceMap, file: FileId) -> (usize, bool) {
        let at = fs::canonicalize(sources.name(file))
            .ok()
            .and_then(|path| self.roots.iter().position(|root| path.starts_with(root)));

        match at {
            Some(root) => (self.owners[root], false),
            None => (self.main, true),
        }
    }

    fn visible(&self, member: usize, dev: bool) -> Vec<usize> {
        let sees = &self.members[member].sees;

        (0..self.roots.len())
            .filter(|&root| {
                let owner = self.owners[root];

                sees.contains(&owner) || (dev && self.dev.contains(&owner))
            })
            .collect()
    }

    fn locate(
        &self,
        sources: &mut SourceMap,
        name: &str,
        member: usize,
        visible: &[usize],
        span: Option<Span>,
    ) -> Result<(FileId, usize), Diagnostic> {
        let relative = module_path(name);

        let mut found = visible
            .iter()
            .map(|&root| (self.roots[root].join(&relative), root))
            .filter(|(path, _)| path.is_file());

        let (path, root) = match (found.next(), found.next()) {
            (Some(found), None) => found,
            (None, _) => {
                return Err(Diagnostic::error(
                    span,
                    self.unreachable(name, &relative, member, visible),
                ));
            }
            (Some((first, _)), Some((second, _))) => {
                return Err(Diagnostic::error(
                    span,
                    format!(
                        "namespace `{name}` is in two roots: {} and {}",
                        first.display(),
                        second.display()
                    ),
                ));
            }
        };

        let bytes = fs::read(&path).map_err(|error| {
            Diagnostic::error(span, format!("cannot read {}: {error}", path.display()))
        })?;

        let file = sources.load_module(&self.roots[root], &module_label(name), bytes)?;

        Ok((file, self.owners[root]))
    }

    fn unreachable(&self, name: &str, relative: &Path, member: usize, visible: &[usize]) -> String {
        let hidden = (0..self.roots.len())
            .find(|root| !visible.contains(root) && self.roots[*root].join(relative).is_file());

        match hidden.map(|root| self.owners[root]) {
            Some(owner) if member == self.main && self.dev.contains(&owner) => format!(
                "namespace `{name}` is in {}, a dev-dependency only an entry \
                 outside every Heka root may require",
                self.who(owner)
            ),
            Some(owner) => format!(
                "namespace `{name}` is in {}, which {} does not depend on",
                self.who(owner),
                self.who(member)
            ),
            None => self.missing(name, relative, visible),
        }
    }

    fn missing(&self, name: &str, relative: &Path, visible: &[usize]) -> String {
        let roots: Vec<String> = visible
            .iter()
            .map(|&root| self.roots[root].display().to_string())
            .collect();

        match roots.is_empty() {
            true => format!(
                "namespace `{name}` needs {} under a Heka root, and none is in reach",
                relative.display()
            ),
            false => format!(
                "namespace `{name}` needs {} under a Heka root, and none holds it: {}",
                relative.display(),
                roots.join(", ")
            ),
        }
    }

    fn who(&self, member: usize) -> String {
        match &self.members[member].name {
            Some(name) => format!("package `{name}`"),
            None => String::from("the workspace"),
        }
    }
}

/// Instance one package lists, the circuit it compiles for
/// one tuple of statics and the module its Rust is emitted as.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Instance {
    /// Rust identifier naming its file and module.
    pub name: String,

    /// Circuit it compiles, as `namespace/name`.
    pub circuit: String,

    /// Static arguments in parameter order, each Heka source
    /// written inline or held in `.hkd` file of the package.
    #[serde(default)]
    pub statics: Vec<Static>,

    /// Vectors the evaluator must accept.
    #[serde(default)]
    pub accepted: Listed,

    /// Vectors the evaluator must refuse.
    #[serde(default)]
    pub refused: Listed,
}

/// Package `hkc build` writes into, the directory its
/// Rust goes to and the instances its manifest lists.
#[derive(Debug)]
pub struct Target {
    dir: PathBuf,
    out: PathBuf,
    target_directory: PathBuf,
    artifacts: PathBuf,
    edition: String,
    instances: Vec<Instance>,
    library: Option<(String, PathBuf)>,
    dependencies: Vec<String>,
    requirements: Vec<(String, String)>,
}

impl Target {
    /// Returns the directory of the package's manifest.
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// Returns the Rust edition of the package,
    /// which rustfmt formats the emitted files under.
    pub fn edition(&self) -> &str {
        &self.edition
    }

    /// Returns the directory the emitted Rust goes to.
    pub fn out(&self) -> &Path {
        &self.out
    }

    /// Returns the target directory cargo resolves for the
    /// package, a configured `build.target-dir` included.
    pub fn target_directory(&self) -> &Path {
        &self.target_directory
    }

    /// Returns the directory in cargo's target directory that
    /// takes each instance's staged graph, preimage and certificate.
    pub fn artifacts(&self) -> &Path {
        &self.artifacts
    }

    /// Returns the instances in manifest order, their names distinct.
    pub fn instances(&self) -> &[Instance] {
        &self.instances
    }

    /// Returns the crate name of the package's library and the
    /// directory of its root file, where the package has one.
    pub fn library(&self) -> Option<(&str, &Path)> {
        self.library
            .as_ref()
            .map(|(name, root)| (name.as_str(), root.as_path()))
    }

    /// Tells whether the manifest declares package `name`
    /// as a normal or dev dependency under its own name.
    pub fn depends_on(&self, name: &str) -> bool {
        self.dependencies
            .iter()
            .any(|dependency| dependency == name)
    }

    /// Returns the version requirement the manifest declares
    /// for package `name` as a normal dependency, where it does.
    pub fn requirement(&self, name: &str) -> Option<&str> {
        self.requirements
            .iter()
            .find(|(dependency, _)| dependency == name)
            .map(|(_, requirement)| requirement.as_str())
    }
}

/// A package of a project, and the packages
/// its modules may require from, itself first.
#[derive(Debug)]
struct Member {
    name: Option<String>,
    sees: Vec<usize>,
}

/// The part of `cargo metadata --format-version 1` a project reads.
#[derive(Deserialize)]
struct Metadata {
    packages: Vec<Package>,
    workspace_members: Vec<String>,
    resolve: Resolve,
    target_directory: PathBuf,
}

/// A package of the graph, dev and build dependencies included.
#[derive(Deserialize)]
struct Package {
    id: String,
    name: String,
    edition: String,
    manifest_path: PathBuf,
    metadata: Option<PackageMetadata>,
    #[serde(default)]
    dependencies: Vec<Dependency>,
    #[serde(default)]
    targets: Vec<BuildTarget>,
}

/// A dependency the package's manifest declares, by package name.
#[derive(Deserialize)]
struct Dependency {
    name: String,
    req: String,
    #[serde(default)]
    kind: Option<String>,
    #[serde(default)]
    rename: Option<String>,
}

/// A target cargo builds of the package, its library among them.
#[derive(Deserialize)]
struct BuildTarget {
    name: String,
    kind: Vec<String>,
    src_path: PathBuf,
}

/// The resolved dependency graph, and the
/// manifest's package unless it is virtual.
#[derive(Deserialize)]
struct Resolve {
    nodes: Vec<Node>,
    root: Option<String>,
}

/// A package of the resolved graph and its dependency edges.
#[derive(Deserialize)]
struct Node {
    id: String,
    deps: Vec<NodeDep>,
}

/// A dependency edge, with every kind the package declares it as.
#[derive(Deserialize)]
struct NodeDep {
    pkg: String,
    dep_kinds: Vec<DepKind>,
}

/// The kind of a dependency edge: `dev`, `build`, or normal when none.
#[derive(Deserialize)]
struct DepKind {
    kind: Option<String>,
}

/// The `[package.metadata.heka]` table as JSON, parsed per package.
#[derive(Deserialize)]
struct PackageMetadata {
    heka: Option<serde_json::Value>,
}

/// The `[package.metadata.heka]` table, with no key
/// but `root`, `out` and the `[[instance]]` tables.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HekaTable {
    root: Option<String>,
    out: Option<String>,
    #[serde(default)]
    instance: Vec<Instance>,
}

/// A module on the require path and the next of its requires to follow.
struct Module {
    name: Option<Sym>,
    file: FileId,
    member: usize,
    via: Option<Require>,
    requires: Vec<Require>,
    next: usize,
}

/// How far the walk has taken a namespace.
enum Mark {
    /// On the require path at this depth: meeting it again closes a cycle.
    Open(usize),

    /// Ordered, after every module it requires.
    Done,
}

/// Gives the label of the module file of `namespace`, its path
/// under its Heka root with `/` between segments on every system.
pub fn module_label(namespace: &str) -> String {
    let mut label = namespace.replace('.', "/");
    label.push_str(".hk");

    label
}

fn module(
    forest: &mut Forest,
    sources: &SourceMap,
    file: FileId,
    member: usize,
    via: Option<Require>,
) -> Result<Module, Diagnostic> {
    let declared = match read_first(forest, sources, file)? {
        Some(first) => header(forest, first)?,
        None => None,
    };

    if let Some(via) = via {
        let expected = forest.name(via.namespace);
        match &declared {
            Some(declared) if declared.name == via.namespace => {}
            Some(declared) => {
                return Err(Diagnostic::error(
                    Some(declared.name_span),
                    format!(
                        "expected namespace `{expected}`, which the file's path names, found `{}`",
                        forest.name(declared.name)
                    ),
                )
                .with_note(via.span, "required here"));
            }
            None => {
                let start = Span {
                    file,
                    start: 0,
                    end: 0,
                };

                return Err(Diagnostic::error(
                    Some(start),
                    format!(
                        "expected `(ns {expected})` first, the namespace the file's path names"
                    ),
                )
                .with_note(via.span, "required here"));
            }
        }
    }

    let (name, requires) = match declared {
        Some(declared) => (Some(declared.name), declared.requires),
        None => (None, Vec::new()),
    };

    Ok(Module {
        name,
        file,
        member,
        via,
        requires,
        next: 0,
    })
}

fn cycle(forest: &Forest, path: &[Module], closing: Require) -> Diagnostic {
    let names: Vec<String> = path
        .iter()
        .filter_map(|module| module.name)
        .chain([closing.namespace])
        .map(|name| format!("`{}`", forest.name(name)))
        .collect();

    let mut diagnostic = Diagnostic::error(
        Some(closing.span),
        format!("require cycle: {}", names.join(" -> ")),
    );

    for module in &path[1..] {
        if let (Some(via), Some(name)) = (module.via, module.name) {
            diagnostic = diagnostic.with_note(
                via.span,
                format!("`{}` is required here", forest.name(name)),
            );
        }
    }

    diagnostic
}

fn metadata(manifest: &Path) -> Result<Metadata, Diagnostic> {
    let cargo = env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"));

    let output = Command::new(cargo)
        .args([
            "metadata",
            "--format-version",
            "1",
            "--locked",
            "--manifest-path",
        ])
        .arg(manifest)
        .output()
        .map_err(|error| {
            Diagnostic::error(None, format!("cannot run `cargo metadata`: {error}"))
        })?;

    if !output.status.success() {
        return Err(Diagnostic::error(
            None,
            format!(
                "`cargo metadata` failed on {}: {}",
                manifest.display(),
                String::from_utf8_lossy(&output.stderr).trim()
            ),
        ));
    }

    serde_json::from_slice(&output.stdout).map_err(|error| {
        Diagnostic::error(
            None,
            format!("cannot read the output of `cargo metadata`: {error}"),
        )
    })
}

fn package_root(package: &Package) -> Result<Option<PathBuf>, Diagnostic> {
    let Package {
        name,
        manifest_path,
        ..
    } = package;

    let fail = |message: String| Diagnostic::error(None, format!("package `{name}`: {message}"));

    let Some(dir) = manifest_path.parent() else {
        return Err(fail(format!(
            "manifest {} has no directory",
            manifest_path.display()
        )));
    };

    let declared = heka(package)?.and_then(|table| table.root);

    let path = match declared {
        Some(root) => dir.join(root),
        None => {
            let default = dir.join(DEFAULT_ROOT);
            match fs::metadata(&default) {
                Ok(found) if found.is_dir() => default,
                Ok(_) => return Ok(None),
                Err(error) if error.kind() == ErrorKind::NotFound => return Ok(None),
                Err(error) => {
                    return Err(fail(format!("cannot open {}: {error}", default.display())));
                }
            }
        }
    };

    let root = directory(&path).map_err(fail)?;

    let package_dir = fs::canonicalize(dir)
        .map_err(|error| fail(format!("cannot open {}: {error}", dir.display())))?;

    match root.starts_with(&package_dir) {
        true => Ok(Some(root)),
        false => Err(fail(format!(
            "the Heka root {} lies outside the package at {}",
            path.display(),
            package_dir.display()
        ))),
    }
}

fn target(package: &Package, target_directory: &Path) -> Result<Target, Diagnostic> {
    let fail =
        |message: String| Diagnostic::error(None, format!("package `{}`: {message}", package.name));

    let Some(dir) = package.manifest_path.parent() else {
        return Err(fail(format!(
            "manifest {} has no directory",
            package.manifest_path.display()
        )));
    };

    let (out, instances) = match heka(package)? {
        Some(table) => (table.out, table.instance),
        None => (None, Vec::new()),
    };

    for (at, instance) in instances.iter().enumerate() {
        if !identifier(&instance.name) {
            return Err(fail(format!(
                "instance `{}` is no lowercase Rust identifier",
                instance.name
            )));
        }

        if instances[..at]
            .iter()
            .any(|other| other.name == instance.name)
        {
            return Err(fail(format!(
                "instance `{}` is listed twice",
                instance.name
            )));
        }

        let statics = instance.statics.iter().filter_map(|entry| match entry {
            Static::File { file } => Some(("static file", file)),
            Static::Source(_) => None,
        });

        let listed = [&instance.accepted, &instance.refused]
            .into_iter()
            .filter_map(|listed| match listed {
                Listed::File { file } => Some(("vector file", file)),
                Listed::Sources(_) => None,
            });

        for (noun, file) in statics.chain(listed) {
            let path = Path::new(file);

            if !inside(path) || path.extension().is_none_or(|ext| ext != "hkd") {
                return Err(fail(format!(
                    "instance `{}`: {noun} {file} names no `.hkd` file inside the package",
                    instance.name
                )));
            }
        }
    }

    let out = out.as_deref().unwrap_or(DEFAULT_OUT);

    if !inside(Path::new(out)) {
        return Err(fail(format!(
            "`out` {out} names no directory inside the package"
        )));
    }

    let library = package
        .targets
        .iter()
        .find(|target| {
            target
                .kind
                .iter()
                .any(|kind| matches!(kind.as_str(), "lib" | "rlib" | "dylib"))
        })
        .and_then(|target| {
            let root = target.src_path.parent()?;

            Some((target.name.clone(), root.to_path_buf()))
        });

    Ok(Target {
        dir: dir.to_path_buf(),
        out: dir.join(out),
        target_directory: target_directory.to_path_buf(),
        artifacts: target_directory.join("heka").join(&package.name),
        edition: package.edition.clone(),
        instances,
        library,
        dependencies: package
            .dependencies
            .iter()
            .filter(|dependency| {
                dependency.kind.as_deref() != Some("build") && dependency.rename.is_none()
            })
            .map(|dependency| dependency.name.clone())
            .collect(),
        requirements: package
            .dependencies
            .iter()
            .filter(|dependency| dependency.kind.is_none() && dependency.rename.is_none())
            .map(|dependency| (dependency.name.clone(), dependency.req.clone()))
            .collect(),
    })
}

fn heka(package: &Package) -> Result<Option<HekaTable>, Diagnostic> {
    let Some(table) = package
        .metadata
        .as_ref()
        .and_then(|tables| tables.heka.as_ref())
    else {
        return Ok(None);
    };

    HekaTable::deserialize(table).map(Some).map_err(|error| {
        Diagnostic::error(
            None,
            format!(
                "package `{}`: `[package.metadata.heka]`: {error}",
                package.name
            ),
        )
    })
}

fn directory(path: &Path) -> Result<PathBuf, String> {
    let root = fs::canonicalize(path)
        .map_err(|error| format!("cannot open the Heka root {}: {error}", path.display()))?;

    match root.is_dir() {
        true => Ok(root),
        false => Err(format!(
            "the Heka root {} is not a directory",
            path.display()
        )),
    }
}

fn module_path(namespace: &str) -> PathBuf {
    let mut path: PathBuf = namespace.split('.').collect();
    path.set_extension("hk");

    path
}

fn identifier(name: &str) -> bool {
    let mut chars = name.chars();

    let starts = chars
        .next()
        .is_some_and(|c| c == '_' || c.is_ascii_lowercase());
    let rest = chars.all(|c| c == '_' || c.is_ascii_lowercase() || c.is_ascii_digit());

    starts && rest && name != "_" && !KEYWORDS.contains(&name)
}

fn inside(path: &Path) -> bool {
    let named = path.components().try_fold(false, |named, part| match part {
        Component::Normal(_) => Some(true),
        Component::CurDir => Some(named),
        _ => None,
    });

    named == Some(true)
}
