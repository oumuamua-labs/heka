// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use sha2::{Digest, Sha256};
use tempfile::TempDir;

const LOOSE: &str = "(defn f [x]\n(g x))\n";
const CANONICAL: &str = "(defn f [x]\n  (g x))\n";

const FIB: &str = include_str!("programs/app/fib.hk");
const BINDING: &str = include_str!("../../heka-std/hk/hekate/keccak.hk");

const ABSORB: &str = "(ns app.absorb (:require [hekate.keccak :as keccak]))\n\
                      (defcircuit absorb [^:secret ^[u64 25] a] (publish (keccak/f1600 a)))\n";

const NATIVE_INSTANCES: &str = "[package]\nname = \"absorb\"\nversion = \"0.1.0\"\n\
                                edition = \"2024\"\n\n[[package.metadata.heka.instance]]\n\
                                name = \"absorb\"\ncircuit = \"app.absorb/absorb\"\n\n[workspace]\n";

const GUESS: &str = "(ns app.guess)\n\
                     (defcircuit guess [^:secret ^u32 x]\n\
                       (let [h ^:unsafe (hint (+% x 1))] (assert= h (+% x 1)) (publish h)))\n";

const GUESS_INSTANCES: &str = "[package]\nname = \"guess\"\nversion = \"0.1.0\"\n\
                               edition = \"2024\"\n\n[[package.metadata.heka.instance]]\n\
                               name = \"guess\"\ncircuit = \"app.guess/guess\"\n\n[workspace]\n";

const FREE: &str = "(ns app.free)\n\
                    (defmacro twice [h] `[~h ~h])\n\
                    (defcircuit free [^:secret ^u32 x ^:secret ^gf64 f]\n\
                      (publish ^:unsafe (hint [x x]))\n\
                      (publish ^:unsafe (hint {:a x :b f}))\n\
                      (publish (twice ^:unsafe (hint (+% x 2))))\n\
                      (publish (loop [i 0, ^u32 a x]\n\
                        (if (< i 3) (recur (inc i) ^:unsafe (hint (+% a 1))) a))))\n";

const FREE_INSTANCES: &str = "[package]\nname = \"free\"\nversion = \"0.1.0\"\n\
                              edition = \"2024\"\n\n[[package.metadata.heka.instance]]\n\
                              name = \"free\"\ncircuit = \"app.free/free\"\n\n[workspace]\n";

const PARITY: &str = "(ns app.parity)\n\
                      (defcircuit parity [^:secret ^u32 x]\n\
                        (loop [i 0, ^u32 a x]\n\
                          (if (< i 8) (recur (inc i) (if (bit i 0) (+% a 1) a)) (publish a))))\n";

const PARITY_INSTANCES: &str = "[package]\nname = \"parity\"\nversion = \"0.1.0\"\n\
                                edition = \"2024\"\n\n[[package.metadata.heka.instance]]\n\
                                name = \"parity\"\ncircuit = \"app.parity/parity\"\n\n\
                                [workspace]\n";

const LOOPS: &str = include_str!("programs/app/loops.hk");
const TAPES: &str = include_str!("programs/app/tapes.hk");

const PACED_INSTANCES: &str = "[package]\nname = \"paced\"\nversion = \"0.1.0\"\n\
                               edition = \"2024\"\n\n[[package.metadata.heka.instance]]\n\
                               name = \"paced\"\ncircuit = \"app.loops/paced\"\n\
                               statics = [\"4\"]\n\n[workspace]\n";

const TAPES_INSTANCES: &str = "[package]\nname = \"tapes\"\nversion = \"0.1.0\"\n\
                               edition = \"2024\"\n\n[[package.metadata.heka.instance]]\n\
                               name = \"words\"\ncircuit = \"app.tapes/words\"\n\n\
                               [[package.metadata.heka.instance]]\n\
                               name = \"mixed\"\ncircuit = \"app.tapes/mixed\"\n\n[workspace]\n";

const ORDERS: &str = "(ns app.orders)\n\
                      (defn folded [n xs]\n\
                        (loop [i 0, ^u32 acc (as u32 0)]\n\
                          (if (< i n) (recur (inc i) (+% (+% acc acc) (xs i))) acc)))\n\
                      (defcircuit joined [^:static e ^:secret ^[u32 e] a ^:secret ^[u32 e] b]\n\
                        (publish (folded (* 2 e) (vec (concat b a)))))\n\
                      (defcircuit thrice [^:static e ^:secret ^[u32 e] a]\n\
                        (publish [(a 0) (folded 2 a) (folded e a)]))\n\
                      (defcircuit permuted [^:secret ^[u32 4] a]\n\
                        (publish (folded 4 (mapv a [2 0 3 1]))))\n\
                      (defcircuit gapped [^:secret ^[u32 4] a]\n\
                        (publish (folded 3 (mapv a [0 2 3]))))\n\
                      (defcircuit opened [^:public ^[u32 2] a ^:secret ^[u32 2] b]\n\
                        (publish (folded 4 (vec (concat b a)))))\n\
                      (defcircuit skipped [^:secret ^[u32 4] a]\n\
                        (let [xs (mapv a [0 1 2 3 0])]\n\
                          (loop [i 0, ^u32 acc (as u32 0)]\n\
                            (if (< i 5)\n\
                              (recur (inc i) (if (< i 4) (+% (+% acc acc) (xs i)) acc))\n\
                              (publish acc)))))\n";

const MANIFEST: &str =
    "[package]\nname = \"fib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[workspace]\n";

const INSTANCES: &str = "[package]\nname = \"fib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
                         [[package.metadata.heka.instance]]\nname = \"fib_10\"\n\
                         circuit = \"app.fib/fib\"\nstatics = [\"10\"]\n\n[workspace]\n";

const FILE_INSTANCES: &str = "[package]\nname = \"fib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
                              [[package.metadata.heka.instance]]\nname = \"fib_10\"\n\
                              circuit = \"app.fib/fib\"\nstatics = [\"10\"]\n\n\
                              [[package.metadata.heka.instance]]\nname = \"fib_file\"\n\
                              circuit = \"app.fib/fib\"\n\
                              statics = [{ file = \"statics/ten.hkd\" }]\n\n[workspace]\n";

const FIB_RECORDS: &str = "[:consts [(as u32 0) (as u32 1)]]\n\
                           [:column bit 0 (cadence 1 10 0 [1])]\n\
                           [:column bit 0 (sparse [10] [1])]\n\
                           [:table app.fib/fib :args]\n\
                           [0 state u32 :witness [] [0 246 247] [:state a [0 246 247]]]\n\
                           [1 state u32 :witness [] [0 256 257] [:state b [0 256 257]]]\n\
                           [2 (prim +%) u32 :witness [0 1] [0 300 308] [:state a [0 246 247]]]\n\
                           [:loop [0 3] nil :every 10 1 [0 229 329] [[0 (c 0)] [1 (c 1)]] \
                           [[(marked 0) [1 2]]] [1]]\n\
                           [:effect :publish [1] 0 (marked 1) 3 [0 316 327] 0]\n";

const FIB_FILES: [(&str, &str); 2] = [("src/lib.rs", ""), ("hk/app/fib.hk", FIB)];

const SEVEN: &str = "(ns app.seven)\n\n(defcircuit seven [^:secret ^u32 x]\n  (assert= x 7))\n";

const SEVENS: &str = "[package]\nname = \"seven\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
                      [[package.metadata.heka.instance]]\nname = \"seven\"\n\
                      circuit = \"app.seven/seven\"\n\n[workspace]\n";

const STEPS: &str = "(ns app.steps)\n\
                     (defn ^:table step [^u32 x] (+% x 1))\n\
                     (defcircuit one [^:secret ^u32 x] (publish (step x)))\n\
                     (defcircuit two [^:secret ^u32 x] (publish (step (step x))))\n\
                     (defcircuit three [^:secret ^u32 x] (publish (step (step (step x)))))\n";

const STEPS_INSTANCES: &str = "[package]\nname = \"steps\"\nversion = \"0.1.0\"\n\
                               edition = \"2024\"\n\n\
                               [[package.metadata.heka.instance]]\nname = \"one\"\n\
                               circuit = \"app.steps/one\"\n\n\
                               [[package.metadata.heka.instance]]\nname = \"two\"\n\
                               circuit = \"app.steps/two\"\n\n\
                               [[package.metadata.heka.instance]]\nname = \"three\"\n\
                               circuit = \"app.steps/three\"\n\n[workspace]\n";

const CALC: &str = "(ns app.calc (:require [app.words :as w]))\n\
                    (def ^:private base 40)\n\
                    (defn plus [x] (+ base x))\n";

const WORDS: &str = "(ns app.words)\n(def two 2)\n";

const PAY: &str = "(ns app.pay)\n(defcircuit pay [^:secret ^u32 x] (assert= x 7))\n";

const KEYS: &str = "(ns app.keys (:require [app.pay :as p]))\n(def x 7)\n";

const PAYS: &str = "[package]\nname = \"pay\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
                    [[package.metadata.heka.instance]]\nname = \"pay\"\n\
                    circuit = \"app.pay/pay\"\n\
                    accepted = [[\"(ns v (:require [app.keys :as k])) k/x\"], \
                    [\"(ns v (:require [app.keys :as k])) (inc 6)\"]]\n\n[workspace]\n";

const BLAKE2B: &str = include_str!("sizes/blake2b.hk");
const BLAKE3: &str = include_str!("sizes/blake3.hk");

const SIZES: &str = "[package]\nname = \"sizes\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
                     [[package.metadata.heka.instance]]\nname = \"blake2b\"\n\
                     circuit = \"sizes.blake2b/one\"\n\n\
                     [[package.metadata.heka.instance]]\nname = \"blake3\"\n\
                     circuit = \"sizes.blake3/one\"\n\n[workspace]\n";

const HARNESS: [&str; 6] = [
    "hekate-crypto",
    "hekate-prover-sys",
    "hekate-scribble",
    "hekate-sdk",
    "hekate-testkit",
    "hekate-verifier",
];

fn project(files: &[(&str, &str)]) -> TempDir {
    let dir = tempfile::tempdir().unwrap();

    for (name, text) in files {
        let path = dir.path().join(name);
        let text = match *name {
            "Cargo.toml" => runtime(text),
            _ => String::from(*text),
        };

        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    stub(&dir, "heka-rt", heka_rt::VERSION);

    dir
}

fn runtime(manifest: &str) -> String {
    match manifest.contains("[package]") {
        true => format!(
            "{manifest}\n[dependencies]\n\
             heka-rt = {{ version = \"={}\", path = \"stubs/heka-rt\" }}\n",
            heka_rt::VERSION
        ),
        false => String::from(manifest),
    }
}

fn stub(dir: &TempDir, name: &str, version: &str) {
    let stub = dir.path().join("stubs").join(name);

    fs::create_dir_all(stub.join("src")).unwrap();
    fs::write(
        stub.join("Cargo.toml"),
        format!("[package]\nname = \"{name}\"\nversion = \"{version}\"\nedition = \"2024\"\n"),
    )
    .unwrap();
    fs::write(stub.join("src/lib.rs"), "").unwrap();
}

fn fib_project(manifest: &str) -> TempDir {
    let dir = project(&[
        ("Cargo.toml", manifest),
        ("src/lib.rs", ""),
        ("hk/app/fib.hk", FIB),
    ]);

    lock(&dir);

    dir
}

fn locked_project(files: &[(&str, &str)]) -> TempDir {
    let dir = project(files);
    lock(&dir);

    dir
}

fn sevens(listed: &str) -> String {
    SEVENS.replacen(
        "circuit = \"app.seven/seven\"\n",
        &format!("circuit = \"app.seven/seven\"\n{listed}"),
        1,
    )
}

fn file_project(ten: &str) -> TempDir {
    let dir = fib_project(FILE_INSTANCES);

    fs::create_dir_all(dir.path().join("statics")).unwrap();
    fs::write(dir.path().join("statics/ten.hkd"), ten).unwrap();

    dir
}

fn harnessed(manifest: &str, files: &[(&str, &str)]) -> TempDir {
    let dir = project(files);

    let mut manifest = format!("{}\n[dev-dependencies]\n", runtime(manifest));
    for name in HARNESS {
        stub(&dir, name, "0.0.0");

        let _ = writeln!(manifest, "{name} = {{ path = \"stubs/{name}\" }}");
    }

    fs::write(dir.path().join("Cargo.toml"), manifest).unwrap();
    lock(&dir);

    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    dir
}

fn lock(dir: &TempDir) {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());

    let locked = Command::new(cargo)
        .args(["generate-lockfile", "--offline"])
        .current_dir(dir.path())
        .output()
        .unwrap();

    assert!(locked.status.success(), "{}", stderr(&locked));
}

/// The peak resident set, in bytes, of the largest
/// single child this process has waited for, its own
/// waited-for children included: never their sum.
fn peak_child_bytes() -> u64 {
    let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();

    // SAFETY: `getrusage` writes one `rusage` through the pointer,
    // which names this buffer, sized and aligned for one.
    let status = unsafe { libc::getrusage(libc::RUSAGE_CHILDREN, usage.as_mut_ptr()) };

    assert_eq!(status, 0, "getrusage: {}", std::io::Error::last_os_error());

    // SAFETY: a zeroed `rusage` holds integers alone,
    // and `getrusage` returned 0 having filled it.
    let usage = unsafe { usage.assume_init() };
    let peak = u64::try_from(usage.ru_maxrss).expect("getrusage gives no negative peak");

    if cfg!(target_os = "macos") {
        peak
    } else {
        peak * 1024
    }
}

fn printed(dir: &TempDir) -> String {
    let output = hkc(dir, &["test"]);

    fs::read_to_string(dir.path().join("tests/heka.rs"))
        .unwrap_or_else(|_| panic!("{}", stderr(&output)))
}

fn hkc(dir: &TempDir, args: &[&str]) -> Output {
    let (named, unset) = match cfg!(feature = "unpinned-checker") {
        true => ("HEKA_CHECK_UNPINNED", "HEKA_CHECK"),
        false => ("HEKA_CHECK", "HEKA_CHECK_UNPINNED"),
    };

    Command::new(env!("CARGO_BIN_EXE_hkc"))
        .args(args)
        .current_dir(dir.path())
        .env("HOME", dir.path().join("home"))
        .env(named, checker())
        .env_remove(unset)
        .output()
        .unwrap()
}

fn checker() -> PathBuf {
    env::var_os("HEKA_CHECK")
        .map(PathBuf::from)
        .expect("hkc's tests name the local heka-check build in HEKA_CHECK")
}

fn hkc_with_checker(dir: &TempDir, args: &[&str], checker: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_hkc"))
        .args(args)
        .current_dir(dir.path())
        .env("HOME", dir.path().join("home"))
        .env("HEKA_CHECK", checker)
        .env_remove("HEKA_CHECK_UNPINNED")
        .output()
        .unwrap()
}

fn hkc_unpinned(dir: &TempDir, args: &[&str], unpinned: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_hkc"))
        .args(args)
        .current_dir(dir.path())
        .env("HOME", dir.path().join("home"))
        .env("HEKA_CHECK_UNPINNED", unpinned)
        .env_remove("HEKA_CHECK")
        .output()
        .unwrap()
}

#[cfg(unix)]
fn downloading(dir: &TempDir, source: &Path) -> (String, PathBuf) {
    use std::os::unix::fs::PermissionsExt;

    let shims = dir.path().join("shims");
    let calls = dir.path().join("curl-calls");
    let curl = shims.join("curl");

    fs::create_dir(&shims).unwrap();
    fs::write(
        &curl,
        format!(
            "#!/bin/sh\necho \"$@\" >> '{}'\n\
             while [ $# -gt 0 ]; do\n  [ \"$1\" = --output ] && out=\"$2\"\n  shift\ndone\n\
             cp '{}' \"$out\"\n",
            calls.display(),
            source.display()
        ),
    )
    .unwrap();
    fs::set_permissions(&curl, fs::Permissions::from_mode(0o755)).unwrap();

    let path = format!(
        "{}:{}",
        shims.display(),
        env::var("PATH").unwrap_or_default()
    );

    (path, calls)
}

#[cfg(unix)]
fn decoyed(dir: &TempDir) -> (String, PathBuf) {
    use std::os::unix::fs::PermissionsExt;

    let decoys = dir.path().join("decoys");
    let ran = dir.path().join("decoy-ran");
    let decoy = decoys.join("heka-check");

    fs::create_dir(&decoys).unwrap();
    fs::write(&decoy, format!("#!/bin/sh\ntouch '{}'\n", ran.display())).unwrap();
    fs::set_permissions(&decoy, fs::Permissions::from_mode(0o755)).unwrap();

    let path = format!(
        "{}:{}",
        decoys.display(),
        env::var("PATH").unwrap_or_default()
    );

    (path, ran)
}

#[cfg(unix)]
fn hkc_downloading(dir: &TempDir, args: &[&str], path: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_hkc"))
        .args(args)
        .current_dir(dir.path())
        .env("HOME", dir.path().join("home"))
        .env_remove("HEKA_CHECK")
        .env_remove("HEKA_CHECK_UNPINNED")
        .env("PATH", path)
        .output()
        .unwrap()
}

fn sha256(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

fn contents(dir: &TempDir, name: &str) -> String {
    fs::read_to_string(dir.path().join(name)).unwrap()
}

fn tables(dir: &TempDir) -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(dir.path().join("src/heka/tables"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect();

    names.sort_unstable();

    names
}

fn instance_file(dir: &TempDir, name: &str) -> String {
    let files: Vec<String> = fs::read_dir(dir.path().join("src/heka"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .filter(|file| file.starts_with(&format!("{name}_")) && file.ends_with(".instance"))
        .collect();

    let [file] = files.as_slice() else {
        panic!("{name} has {files:?}");
    };

    format!("src/heka/{file}")
}

fn artifacts(dir: &TempDir) -> PathBuf {
    let output = Command::new(env!("CARGO"))
        .args([
            "metadata",
            "--format-version",
            "1",
            "--no-deps",
            "--offline",
        ])
        .current_dir(dir.path())
        .output()
        .unwrap();
    let metadata: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let target = metadata["target_directory"].as_str().unwrap();
    let package = metadata["packages"][0]["name"].as_str().unwrap();

    Path::new(target).join("heka").join(package)
}

fn artifact(dir: &TempDir, name: &str) -> Vec<u8> {
    fs::read(artifacts(dir).join(name)).unwrap()
}

fn stdout(output: &Output) -> &str {
    std::str::from_utf8(&output.stdout).unwrap()
}

fn stderr(output: &Output) -> &str {
    std::str::from_utf8(&output.stderr).unwrap()
}

fn unwarned(output: &Output) -> &str {
    let said = stderr(output);

    match cfg!(feature = "unpinned-checker") {
        true => {
            let (warning, rest) = said.split_once('\n').unwrap_or((said, ""));

            assert!(
                warning.starts_with("warning: HEKA_CHECK_UNPINNED names heka-check at "),
                "{said}"
            );

            rest
        }
        false => said,
    }
}

#[test]
fn fmt_rewrites_files_in_place() {
    let dir = project(&[("a.hk", LOOSE), ("lib/b.hk", LOOSE)]);
    let output = hkc(&dir, &["fmt"]);

    assert!(output.status.success());
    assert_eq!(stdout(&output), "");
    assert_eq!(contents(&dir, "a.hk"), CANONICAL);
    assert_eq!(contents(&dir, "lib/b.hk"), CANONICAL);
}

#[test]
fn fmt_check_lists_unformatted_files_and_fails() {
    let dir = project(&[("a.hk", LOOSE), ("b.hk", CANONICAL), ("c/d.hk", LOOSE)]);
    let output = hkc(&dir, &["fmt", "--check"]);

    assert_eq!(output.status.code(), Some(1));
    assert_eq!(stdout(&output), "./a.hk\n./c/d.hk\n");
    assert_eq!(contents(&dir, "a.hk"), LOOSE);
    assert_eq!(contents(&dir, "c/d.hk"), LOOSE);
}

#[test]
fn fmt_check_passes_canonical_files() {
    let dir = project(&[("a.hk", CANONICAL), ("b/c.hk", CANONICAL)]);
    let output = hkc(&dir, &["fmt", "--check"]);

    assert!(output.status.success());
    assert_eq!(stdout(&output), "");
}

#[test]
fn fmt_walk_skips_target_hidden_and_other_files() {
    let dir = project(&[
        ("target/a.hk", LOOSE),
        ("lib/target/b.hk", LOOSE),
        (".git/c.hk", LOOSE),
        (".d.hk", LOOSE),
        ("e.txt", LOOSE),
    ]);
    let output = hkc(&dir, &["fmt", "--check"]);

    assert!(output.status.success());
    assert_eq!(stdout(&output), "");
}

#[test]
fn fmt_formats_named_file_of_any_extension() {
    let dir = project(&[("notes.txt", LOOSE)]);
    let output = hkc(&dir, &["fmt", "notes.txt"]);

    assert!(output.status.success());
    assert_eq!(contents(&dir, "notes.txt"), CANONICAL);
}

#[test]
fn fmt_reports_syntax_error_and_keeps_file() {
    let dir = project(&[("a.hk", "(defn f\n  [x]"), ("b.hk", LOOSE)]);
    let output = hkc(&dir, &["fmt"]);

    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        stderr(&output),
        "./a.hk:1:1: error: unclosed `(`: expected `)` before the end of the file\n"
    );
    assert_eq!(contents(&dir, "a.hk"), "(defn f\n  [x]");
    assert_eq!(contents(&dir, "b.hk"), CANONICAL);
}

#[test]
fn fmt_reports_missing_path() {
    let dir = project(&[]);
    let output = hkc(&dir, &["fmt", "missing.hk"]);

    assert_eq!(output.status.code(), Some(1));
    assert!(stderr(&output).starts_with("error: missing.hk: "));
}

#[cfg(unix)]
#[test]
fn fmt_keeps_file_mode() {
    use std::os::unix::fs::PermissionsExt;

    let dir = project(&[("a.hk", LOOSE)]);
    let path = dir.path().join("a.hk");

    fs::set_permissions(&path, fs::Permissions::from_mode(0o640)).unwrap();

    assert!(hkc(&dir, &["fmt"]).status.success());
    assert_eq!(contents(&dir, "a.hk"), CANONICAL);
    assert_eq!(
        fs::metadata(&path).unwrap().permissions().mode() & 0o777,
        0o640
    );
}

#[cfg(unix)]
#[test]
fn fmt_walk_skips_symlinks() {
    use std::os::unix::fs::symlink;

    let outside = project(&[("a.hk", LOOSE)]);
    let dir = project(&[]);

    symlink(outside.path().join("a.hk"), dir.path().join("link.hk")).unwrap();

    let output = hkc(&dir, &["fmt", "--check"]);

    assert!(output.status.success());
    assert_eq!(stdout(&output), "");
}

#[cfg(unix)]
#[test]
fn fmt_writes_through_named_symlink() {
    use std::os::unix::fs::symlink;

    let outside = project(&[("a.hk", LOOSE)]);
    let dir = project(&[]);
    let link = dir.path().join("link.hk");

    symlink(outside.path().join("a.hk"), &link).unwrap();

    assert!(hkc(&dir, &["fmt", "link.hk"]).status.success());
    assert!(
        fs::symlink_metadata(&link)
            .unwrap()
            .file_type()
            .is_symlink()
    );
    assert_eq!(contents(&outside, "a.hk"), CANONICAL);
}

#[test]
fn ir_prints_staged_fib_as_heka_data() {
    let dir = fib_project(MANIFEST);

    let output = hkc(&dir, &["ir", "--pass", "stage", "app.fib/fib", "10"]);

    assert!(output.status.success(), "{}", stderr(&output));

    let (version, rest) = stdout(&output).split_once('\n').unwrap();
    let (files, records) = rest.split_once('\n').unwrap();

    assert_eq!(version, "[:version 1]");
    assert_eq!(files, "[:files [\"app/fib.hk\"]]");
    assert_eq!(records, FIB_RECORDS);
}

#[test]
fn ir_prints_checked_fib_loops() {
    let dir = fib_project(MANIFEST);

    let output = hkc(&dir, &["ir", "--pass", "check", "app.fib/fib", "10"]);
    let text = stdout(&output);

    assert!(output.status.success(), "{}", stderr(&output));
    assert!(text.starts_with("table "), "{text}");
    assert!(
        text.contains(
            "/hk/app/fib.hk:8:3\n  i integer fixed\n  a u32 witness\n  b u32 witness\n  \
             recur when "
        ),
        "{text}"
    );
    assert!(text.ends_with("/hk/app/fib.hk:9:9\n  exit u32\n"), "{text}");
}

#[test]
fn ir_prints_fib_schedule() {
    let dir = fib_project(MANIFEST);

    let output = hkc(&dir, &["ir", "--pass", "schedule", "app.fib/fib", "10"]);

    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "[:table app.fib/fib 11 1 16]\n[:loop 0 1 11]\n"
    );
}

#[test]
fn ir_prints_fib_layout() {
    let dir = fib_project(MANIFEST);

    let output = hkc(&dir, &["ir", "--pass", "layout", "app.fib/fib", "10"]);

    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "[:table app.fib/fib 13 4 99]\n\
         [:expand-bits 2 b32 [0 u32 :both] [1 u32 :both]]\n\
         [:expand-bits 1 b32 [2 :cells 31] [:tail 1]]\n\
         [:reuse-pass-through 0 2]\n\
         [:control-bits 1 [:gate [nil :every 0 14]]]\n"
    );
}

#[test]
fn ir_prints_fib_assembly() {
    let dir = fib_project(MANIFEST);

    let output = hkc(&dir, &["ir", "--pass", "assembly", "app.fib/fib", "10"]);
    let text = stdout(&output);

    assert!(output.status.success(), "{}", stderr(&output));
    assert!(text.starts_with("[:table app.fib/fib 11 1 16]\n"), "{text}");

    // 31 carries of `+%`, its arena's tail and one transition per state
    assert_eq!(text.matches("[:root ").count(), 34, "{text}");
    assert!(
        text.ends_with(
            "[:fix 98 (cadence 1 15 0 [1])]\n\
             [:boundary 96 0 0]\n\
             [:boundary 97 0 1]\n\
             [:slot 0 97 10]\n"
        ),
        "{text}"
    );
}

#[test]
fn ir_prints_fib_constraints() {
    let dir = fib_project(MANIFEST);

    let output = hkc(&dir, &["ir", "--pass", "constraints", "app.fib/fib", "10"]);
    let text = stdout(&output);

    assert!(output.status.success(), "{}", stderr(&output));
    assert!(text.starts_with("[:table app.fib/fib 11 1 16]\n"), "{text}");
    assert!(text.contains(" 2 (* gate (+ a' b))]\n"), "{text}");
    assert!(
        text.ends_with(
            "[:fix gate (cadence 1 15 0 [1])]\n\
             [:boundary a 0 0]\n\
             [:boundary b 0 1]\n\
             [:slot 0 b 10]\n"
        ),
        "{text}"
    );
}

#[test]
fn report_prints_tables() {
    let dir = fib_project(INSTANCES);

    let output = hkc(&dir, &["report"]);

    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "fib_10 = app.fib/fib 10\n\
         app.fib/fib: 11 rows of 16, 13 bytes per row\n  \
         expand-bits 2 B32: a, b\n  \
         expand-bits 1 B32: +% app/fib.hk:10:24 cells 31, tail 1\n  \
         reuse-pass-through 0 2: a, b\n  \
         control-bits 1: gate\n  \
         34 roots, degree 2\n  \
         pins a@0 = 0, b@0 = 1\n  \
         public b@10 -> slot 0\n"
    );
}

#[test]
fn build_check_flags_stale_lock() {
    let dir = fib_project(INSTANCES);

    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));
    assert!(contents(&dir, "heka.lock").contains("name = \"fib_10\""));
    assert!(!dir.path().join("src/heka/rt").exists());

    let clean = hkc(&dir, &["build", "--check"]);

    assert!(clean.status.success(), "{}", stderr(&clean));
    assert_eq!(stdout(&clean), "");

    let lock = contents(&dir, "heka.lock").replace("statics = [\"10\"]", "statics = [\"11\"]");

    fs::write(dir.path().join("heka.lock"), lock).unwrap();

    let stale = hkc(&dir, &["build", "--check"]);

    assert!(!stale.status.success());
    assert!(
        stdout(&stale).ends_with("heka.lock\n"),
        "{}",
        stdout(&stale)
    );
}

#[test]
fn build_writes_preimage_lock_pins() {
    let dir = fib_project(INSTANCES);
    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let preimage = artifact(&dir, "fib_10.preimage");
    let pinned = format!("program-id = \"{}\"", blake3::hash(&preimage).to_hex());

    assert!(preimage.starts_with(b"hekate-program-id-v2"));
    assert!(
        contents(&dir, "heka.lock").contains(&pinned),
        "{}",
        contents(&dir, "heka.lock")
    );
    assert!(artifact(&dir, "fib_10.stage").starts_with(b"[:version 1]\n"));
    assert!(!dir.path().join("src/heka/fib_10.stage").exists());
}

#[test]
fn build_accepts_select_on_fixed_test() {
    let dir = locked_project(&[
        ("Cargo.toml", PARITY_INSTANCES),
        ("src/lib.rs", ""),
        ("hk/app/parity.hk", PARITY),
    ]);

    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let certificate = String::from_utf8(artifact(&dir, "parity.certificate")).unwrap();
    let Some(column) = certificate
        .lines()
        .find(|line| line.starts_with("[:column 0 "))
    else {
        panic!("certificate places no fixed column 0:\n{certificate}");
    };

    assert!(
        column.starts_with("[:column 0 nil ") && column.ends_with(" 1]"),
        "{column}"
    );
}

#[test]
fn build_accepts_fixed_test_read_off_its_row() {
    let dir = locked_project(&[
        ("Cargo.toml", PACED_INSTANCES),
        ("src/lib.rs", ""),
        ("hk/app/loops.hk", LOOPS),
    ]);

    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let certificate = String::from_utf8(artifact(&dir, "paced.certificate")).unwrap();
    let rows = certificate.lines().find(|line| line.starts_with("[:rows "));
    let column = certificate
        .lines()
        .find(|line| line.starts_with("[:column 0 nil "));

    assert_eq!(rows, Some("[:rows [0 0 0 0 0 4 4]]"), "{certificate}");
    assert!(
        column.is_some_and(|column| column.ends_with(" 1]")),
        "{certificate}"
    );
}

#[test]
fn build_binds_input_read_in_two_orders() {
    let dir = locked_project(&[
        ("Cargo.toml", TAPES_INSTANCES),
        ("src/lib.rs", ""),
        ("hk/app/tapes.hk", TAPES),
    ]);

    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let certificate = String::from_utf8(artifact(&dir, "words.certificate")).unwrap();
    let binds: Vec<&str> = certificate
        .lines()
        .filter(|line| line.starts_with("[:bind "))
        .collect();

    assert_eq!(
        binds,
        [
            "[:bind 0 :holder 0 1 1]",
            "[:bind 1 :holder 0 1 1]",
            "[:bind 5 :follower 0 3 2]",
        ],
        "{certificate}"
    );
}

#[test]
fn build_keeps_no_caller_column_for_passed_stream() {
    let dir = locked_project(&[
        ("Cargo.toml", TAPES_INSTANCES),
        ("src/lib.rs", ""),
        ("hk/app/tapes.hk", TAPES),
    ]);

    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let certificate = String::from_utf8(artifact(&dir, "mixed.certificate")).unwrap();
    let caller = certificate.split("[:table 1 ").next().unwrap_or_default();
    let needs: Vec<&str> = caller
        .lines()
        .filter(|line| line.starts_with("[:need "))
        .collect();

    assert_eq!(
        needs,
        [
            "[:need 1 :none]",
            "[:need 2 :none]",
            "[:need 3 :none]",
            "[:need 4 :none]",
        ],
        "{certificate}"
    );
    assert!(!caller.contains("[:cells "), "{certificate}");
}

#[test]
fn build_keeps_no_column_for_input_one_stream_reads() {
    let joined = |e: u32| -> Vec<u32> { (e..2 * e).chain(0..e).collect() };
    let thrice = |e: u32| -> Vec<u32> { [0, 0].into_iter().chain(2..e).collect() };

    let cases = [
        ("joined_4", "joined", "[\"4\"]", joined(4), vec![]),
        ("joined_64", "joined", "[\"64\"]", joined(64), vec![]),
        ("thrice_4", "thrice", "[\"4\"]", thrice(4), vec![0, 1]),
        ("thrice_64", "thrice", "[\"64\"]", thrice(64), vec![0, 1]),
        ("permuted", "permuted", "[]", vec![1, 3, 0, 2], vec![]),
        ("gapped", "gapped", "[]", vec![0, 0, 1, 2], vec![]),
        ("opened", "opened", "[]", vec![2, 3, 0, 1], vec![]),
        ("skipped", "skipped", "[]", vec![0, 1, 2, 3], vec![]),
    ];

    let mut manifest = MANIFEST.to_owned();
    for (name, circuit, statics, ..) in &cases {
        manifest.push_str(&format!(
            "\n[[package.metadata.heka.instance]]\nname = \"{name}\"\n\
             circuit = \"app.orders/{circuit}\"\nstatics = {statics}\n"
        ));
    }

    let dir = locked_project(&[
        ("Cargo.toml", &manifest),
        ("src/lib.rs", ""),
        ("hk/app/orders.hk", ORDERS),
    ]);

    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    for (name, _, _, rows, columns) in &cases {
        let certificate =
            String::from_utf8(artifact(&dir, &format!("{name}.certificate"))).unwrap();
        let placed: Vec<String> = rows.iter().map(u32::to_string).collect();
        let committed: Vec<usize> = certificate
            .lines()
            .filter_map(|line| {
                let (node, _) = line.strip_prefix("[:face ")?.split_once(' ')?;

                node.parse().ok()
            })
            .filter(|&node| node < rows.len())
            .collect();

        assert!(
            certificate.contains(&format!("[:rows [{} ", placed.join(" "))),
            "{name}: {certificate}"
        );
        assert_eq!(&committed, columns, "{name}: {certificate}");
    }
}

#[test]
fn build_exports_pinned_program_id() {
    let dir = fib_project(INSTANCES);
    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let module = contents(&dir, "src/heka/fib_10.rs");
    let Some((_, exported)) =
        module.split_once("pub const PROGRAM_ID: hekate_program::digest::ProgramId = [")
    else {
        panic!("fib_10.rs exports no PROGRAM_ID:\n{module}");
    };

    assert!(exported.contains("pub fn program<F>()"), "{module}");

    let bytes: Vec<u8> = exported
        .split(']')
        .next()
        .unwrap()
        .split(',')
        .map(str::trim)
        .filter(|byte| !byte.is_empty())
        .map(|byte| u8::from_str_radix(byte.trim_start_matches("0x"), 16).unwrap())
        .collect();

    assert_eq!(
        bytes,
        blake3::hash(&artifact(&dir, "fib_10.preimage")).as_bytes()
    );
}

#[test]
fn build_lock_records_acceptance() {
    let dir = fib_project(INSTANCES);
    let built = hkc_with_checker(&dir, &["build"], &checker());

    assert!(built.status.success(), "{}", stderr(&built));

    let recorded = format!(
        "stage = \"{}\"\ncertificate = \"{}\"\nstatement = \"{}\"\nchecker = \"{}\"\n",
        sha256(&artifact(&dir, "fib_10.stage")),
        sha256(&artifact(&dir, "fib_10.certificate")),
        sha256(include_bytes!("../../formal/fingerprints.txt")),
        sha256(include_bytes!("../checker.txt"))
    );

    assert!(
        contents(&dir, "heka.lock").contains(&recorded),
        "{}",
        contents(&dir, "heka.lock")
    );
}

#[test]
fn build_refuses_missing_checker() {
    let dir = fib_project(INSTANCES);
    let refused = hkc_with_checker(&dir, &["build"], &dir.path().join("absent"));

    assert!(!refused.status.success());
    assert!(
        stderr(&refused).contains("cannot read heka-check at"),
        "{}",
        stderr(&refused)
    );
    assert!(!dir.path().join("heka.lock").exists());
    assert!(!dir.path().join("src/heka").exists());
}

#[test]
fn build_refuses_named_checker_off_pin() {
    let dir = fib_project(INSTANCES);
    let impostor = Path::new(env!("CARGO_BIN_EXE_hkc"));
    let refused = hkc_with_checker(&dir, &["build"], impostor);

    assert!(!refused.status.success());
    assert!(
        stderr(&refused).contains(&format!("{}, which hashes to ", impostor.display())),
        "{}",
        stderr(&refused)
    );
    assert!(!dir.path().join("heka.lock").exists());
    assert!(!dir.path().join("src/heka").exists());
}

#[test]
fn build_skips_checker_on_instances_this_machine_accepted() {
    let dir = fib_project(INSTANCES);
    let built = hkc_with_checker(&dir, &["build"], &checker());

    assert!(built.status.success(), "{}", stderr(&built));

    let absent = dir.path().join("absent");
    let rebuilt = hkc_with_checker(&dir, &["build"], &absent);

    assert!(rebuilt.status.success(), "{}", stderr(&rebuilt));

    fs::remove_dir_all(dir.path().join("home")).unwrap();

    let refused = hkc_with_checker(&dir, &["build"], &absent);

    assert!(!refused.status.success());
    assert!(
        stderr(&refused).contains("cannot read heka-check at"),
        "{}",
        stderr(&refused)
    );
}

#[cfg(unix)]
#[test]
fn build_runs_checker_it_hashed() {
    let dir = fib_project(INSTANCES);

    fs::copy(checker(), dir.path().join("heka-check")).unwrap();

    let (path, ran) = decoyed(&dir);
    let built = Command::new(env!("CARGO_BIN_EXE_hkc"))
        .args(["build"])
        .current_dir(dir.path())
        .env("HOME", dir.path().join("home"))
        .env("HEKA_CHECK", "heka-check")
        .env_remove("HEKA_CHECK_UNPINNED")
        .env("PATH", path)
        .output()
        .unwrap();

    assert!(built.status.success(), "{}", stderr(&built));
    assert!(
        !ran.exists(),
        "hkc ran the heka-check on PATH, not the file it hashed"
    );
}

#[test]
fn build_holds_named_checker_to_pin_beside_kept_build() {
    let dir = fib_project(INSTANCES);
    let built = hkc_with_checker(&dir, &["build"], &checker());

    assert!(built.status.success(), "{}", stderr(&built));

    let kept = dir.path().join("home/.cache/hkc").join(format!(
        "heka-check-{}",
        sha256(&fs::read(checker()).unwrap())
    ));

    assert_eq!(fs::read(&kept).unwrap(), fs::read(checker()).unwrap());

    let impostor = Path::new(env!("CARGO_BIN_EXE_hkc"));
    let refused = hkc_with_checker(&dir, &["build", "--check"], impostor);

    assert!(!refused.status.success());
    assert!(
        stderr(&refused).contains(&format!("{}, which hashes to ", impostor.display())),
        "{}",
        stderr(&refused)
    );
}

#[cfg(feature = "unpinned-checker")]
#[test]
fn build_lock_records_unpinned_checker() {
    let dir = fib_project(INSTANCES);
    let built = hkc_unpinned(&dir, &["build"], &checker());
    let digest = sha256(&fs::read(checker()).unwrap());
    let warned = format!(
        "warning: HEKA_CHECK_UNPINNED names heka-check at {}, SHA-256 {digest}, \
         which runs off hkc's pin",
        checker().display()
    );

    assert!(built.status.success(), "{}", stderr(&built));
    assert!(stderr(&built).contains(&warned), "{}", stderr(&built));

    let recorded = format!("checker = \"unpinned {digest}\"\n");

    assert!(
        contents(&dir, "heka.lock").contains(&recorded),
        "{}",
        contents(&dir, "heka.lock")
    );
}

#[cfg(feature = "unpinned-checker")]
#[test]
fn build_rechecks_unpinned_acceptance_with_pin() {
    let dir = fib_project(INSTANCES);
    let built = hkc_unpinned(&dir, &["build"], &checker());

    assert!(built.status.success(), "{}", stderr(&built));

    let lock = contents(&dir, "heka.lock");
    let absent = dir.path().join("absent");
    let refused = hkc_with_checker(&dir, &["build"], &absent);

    assert!(!refused.status.success());
    assert!(
        stderr(&refused).contains(&format!("cannot read heka-check at {}", absent.display())),
        "{}",
        stderr(&refused)
    );
    assert_eq!(contents(&dir, "heka.lock"), lock);
}

#[cfg(all(unix, feature = "unpinned-checker"))]
#[test]
fn build_rechecks_with_second_unpinned_checker() {
    use std::os::unix::fs::PermissionsExt;

    let dir = fib_project(INSTANCES);
    let built = hkc_unpinned(&dir, &["build"], &checker());

    assert!(built.status.success(), "{}", stderr(&built));

    let ran = dir.path().join("second-ran");
    let second = dir.path().join("second-heka-check");

    fs::write(
        &second,
        format!(
            "#!/bin/sh\ntouch '{}'\nexec '{}' \"$@\"\n",
            ran.display(),
            checker().display()
        ),
    )
    .unwrap();
    fs::set_permissions(&second, fs::Permissions::from_mode(0o755)).unwrap();

    let rebuilt = hkc_unpinned(&dir, &["build"], &second);
    let recorded = format!(
        "checker = \"unpinned {}\"\n",
        sha256(&fs::read(&second).unwrap())
    );

    assert!(rebuilt.status.success(), "{}", stderr(&rebuilt));
    assert!(ran.exists(), "hkc took first build's acceptance for second");
    assert!(
        contents(&dir, "heka.lock").contains(&recorded),
        "{}",
        contents(&dir, "heka.lock")
    );
}

#[cfg(feature = "unpinned-checker")]
#[test]
fn build_refuses_unpinned_beside_pinned_checker() {
    let dir = fib_project(INSTANCES);
    let refused = Command::new(env!("CARGO_BIN_EXE_hkc"))
        .args(["build"])
        .current_dir(dir.path())
        .env("HOME", dir.path().join("home"))
        .env("HEKA_CHECK", checker())
        .env("HEKA_CHECK_UNPINNED", checker())
        .output()
        .unwrap();

    assert!(!refused.status.success());
    assert!(
        stderr(&refused).contains("both HEKA_CHECK and HEKA_CHECK_UNPINNED name heka-check"),
        "{}",
        stderr(&refused)
    );
    assert!(!dir.path().join("heka.lock").exists());
}

#[cfg(all(unix, feature = "unpinned-checker"))]
#[test]
fn build_runs_unpinned_checker_it_hashed() {
    let dir = fib_project(INSTANCES);

    fs::copy(checker(), dir.path().join("heka-check")).unwrap();

    let (path, ran) = decoyed(&dir);
    let built = Command::new(env!("CARGO_BIN_EXE_hkc"))
        .args(["build"])
        .current_dir(dir.path())
        .env("HOME", dir.path().join("home"))
        .env("HEKA_CHECK_UNPINNED", "heka-check")
        .env_remove("HEKA_CHECK")
        .env("PATH", path)
        .output()
        .unwrap();

    assert!(built.status.success(), "{}", stderr(&built));
    assert!(
        !ran.exists(),
        "hkc ran the heka-check on PATH, not the file it hashed"
    );
}

#[cfg(not(feature = "unpinned-checker"))]
#[test]
fn build_refuses_unpinned_checker_without_feature() {
    let dir = fib_project(INSTANCES);
    let refused = hkc_unpinned(&dir, &["build"], &checker());

    assert!(!refused.status.success());
    assert!(
        stderr(&refused).contains("built without its `unpinned-checker` feature"),
        "{}",
        stderr(&refused)
    );
    assert!(!dir.path().join("heka.lock").exists());
    assert!(!dir.path().join("src/heka").exists());
}

#[cfg(unix)]
#[test]
fn build_refuses_download_hashing_off_pin() {
    let dir = fib_project(INSTANCES);
    let forged = dir.path().join("forged");

    fs::write(&forged, b"no heka-check").unwrap();

    let (path, _) = downloading(&dir, &forged);
    let refused = hkc_downloading(&dir, &["build"], &path);

    assert!(!refused.status.success());
    assert!(
        stderr(&refused).contains("hashes to ") && stderr(&refused).contains("and hkc pins "),
        "{}",
        stderr(&refused)
    );
    assert_eq!(
        fs::read_dir(dir.path().join("home/.cache/hkc"))
            .unwrap()
            .count(),
        0
    );
    assert!(!dir.path().join("heka.lock").exists());
}

#[cfg(unix)]
#[test]
fn build_downloads_pinned_checker_once() {
    let dir = fib_project(INSTANCES);
    let (path, calls) = downloading(&dir, &checker());
    let built = hkc_downloading(&dir, &["build"], &path);

    assert!(built.status.success(), "{}", stderr(&built));

    let rechecked = hkc_downloading(&dir, &["build", "--check"], &path);

    assert!(rechecked.status.success(), "{}", stderr(&rechecked));
    assert_eq!(fs::read_to_string(&calls).unwrap().lines().count(), 1);
}

#[cfg(unix)]
#[test]
fn build_replaces_link_at_artifact_without_following_it() {
    let dir = fib_project(INSTANCES);
    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let victim = dir.path().join("victim");
    let stage = artifacts(&dir).join("fib_10.stage");

    fs::write(&victim, "kept\n").unwrap();
    fs::remove_file(&stage).unwrap();
    std::os::unix::fs::symlink(&victim, &stage).unwrap();

    let rebuilt = hkc(&dir, &["build"]);

    assert!(rebuilt.status.success(), "{}", stderr(&rebuilt));
    assert_eq!(fs::read_to_string(&victim).unwrap(), "kept\n");
    assert!(fs::symlink_metadata(&stage).unwrap().is_file());
    assert!(fs::read(&stage).unwrap().starts_with(b"[:version 1]\n"));
}

#[cfg(unix)]
#[test]
fn build_refuses_link_toward_artifacts() {
    let dir = fib_project(INSTANCES);
    let outside = dir.path().join("outside");
    let artifacts = artifacts(&dir);

    fs::create_dir(&outside).unwrap();
    fs::create_dir_all(artifacts.parent().unwrap()).unwrap();
    std::os::unix::fs::symlink(&outside, &artifacts).unwrap();

    let refused = hkc(&dir, &["build"]);

    assert!(!refused.status.success());
    assert!(
        stderr(&refused).contains("is a link or a file"),
        "{}",
        stderr(&refused)
    );
    assert_eq!(fs::read_dir(&outside).unwrap().count(), 0);
    assert!(!dir.path().join("heka.lock").exists());
}

#[test]
fn build_check_reruns_checker_on_every_entry() {
    let dir = fib_project(INSTANCES);
    let built = hkc_with_checker(&dir, &["build"], &checker());

    assert!(built.status.success(), "{}", stderr(&built));

    let rechecked = hkc_with_checker(&dir, &["build", "--check"], &dir.path().join("absent"));

    assert!(!rechecked.status.success());
    assert!(
        stderr(&rechecked).contains("cannot read heka-check at"),
        "{}",
        stderr(&rechecked)
    );
    assert_eq!(stdout(&rechecked), "");
}

#[test]
fn build_writes_fib_certificate() {
    let dir = fib_project(INSTANCES);
    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));
    assert_eq!(
        String::from_utf8(artifact(&dir, "fib_10.certificate")).unwrap(),
        "[:version 1]\n\
         [:table 0 0 [0 0 0 0 0] 11 1 16]\n\
         [:loop 0 0 1 11]\n\
         [:rows [0 0 0]]\n\
         [:face 0 96 0 32]\n\
         [:face 1 97 32 32]\n\
         [:need 2 :word]\n\
         [:cells 2 nil 64 31]\n\
         [:gate 0 98]\n\
         [:tail 95 1]\n\
         [:roots :entry (node 2) :always 31]\n\
         [:roots :tail (tail 0) :always 1]\n\
         [:roots :transition (step 0 0) (bit 0) 1]\n\
         [:roots :transition (step 1 0) (bit 0) 1]\n"
    );
}

#[test]
fn build_names_failing_instance() {
    let dir = fib_project(
        "[package]\nname = \"fib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
         [[package.metadata.heka.instance]]\nname = \"fib_10\"\n\
         circuit = \"app.fib/fib\"\nstatics = [\"10\"]\n\n\
         [[package.metadata.heka.instance]]\nname = \"unknown\"\n\
         circuit = \"app.fib/nope\"\n\n[workspace]\n",
    );

    let output = hkc(&dir, &["build"]);

    assert!(!output.status.success());
    assert!(
        stderr(&output).ends_with("note: in instance `unknown`\n"),
        "{}",
        stderr(&output)
    );
    assert!(!dir.path().join("heka.lock").exists());
}

#[test]
fn build_removes_dropped_instance() {
    let two = INSTANCES.replace(
        "\n[workspace]\n",
        "\n[[package.metadata.heka.instance]]\nname = \"fib_11\"\n\
         circuit = \"app.fib/fib\"\nstatics = [\"11\"]\n\n[workspace]\n",
    );

    let dir = fib_project(&two);
    let heka = dir.path().join("src/heka");

    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));
    assert!(heka.join("fib_11.rs").is_file());
    assert_eq!(tables(&dir).len(), 2);

    let dropped = instance_file(&dir, "fib_11");

    fs::write(heka.join("notes.rs"), "pub const NOTE: u8 = 0;\n").unwrap();
    fs::write(heka.join("tables/notes.table"), "mine\n").unwrap();
    fs::write(dir.path().join("Cargo.toml"), runtime(INSTANCES)).unwrap();

    let stale = hkc(&dir, &["build", "--check"]);
    let listed = stdout(&stale);

    assert!(!stale.status.success());
    assert!(listed.contains(&format!("{dropped}\n")), "{listed}");
    assert!(listed.contains("src/heka/fib_11.rs\n"), "{listed}");
    assert!(listed.contains("src/heka/tables/app_fib_fib_"), "{listed}");
    assert!(!listed.contains("notes"), "{listed}");

    let rebuilt = hkc(&dir, &["build"]);

    assert!(rebuilt.status.success(), "{}", stderr(&rebuilt));
    assert!(!dir.path().join(dropped).exists());
    assert!(!heka.join("fib_11.rs").exists());
    assert!(heka.join("notes.rs").is_file());
    assert_eq!(tables(&dir)[1..], ["notes.table"]);
    assert!(!artifacts(&dir).join("fib_11.stage").exists());
    assert!(!artifacts(&dir).join("fib_11.preimage").exists());
    assert!(!artifacts(&dir).join("fib_11.certificate").exists());
    assert!(artifacts(&dir).join("fib_10.stage").is_file());
    assert_eq!(stdout(&hkc(&dir, &["build", "--check"])), "");
}

#[test]
fn build_removes_old_runtime() {
    let dir = fib_project(INSTANCES);
    let runtime = dir.path().join("src/heka/rt");

    fs::create_dir_all(&runtime).unwrap();
    fs::write(
        runtime.join("plan.rs"),
        "// @generated by hkc 0.1.0. Do not edit.\n",
    )
    .unwrap();

    let stale = hkc(&dir, &["build", "--check"]);
    let listed = stdout(&stale);

    assert!(!stale.status.success());
    assert!(listed.contains("/src/heka/rt/plan.rs\n"), "{listed}");
    assert!(listed.ends_with("/src/heka/rt\n"), "{listed}");

    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));
    assert!(!runtime.exists());

    fs::create_dir_all(&runtime).unwrap();
    fs::write(
        runtime.join("plan.rs"),
        "// @generated by hkc 0.1.0. Do not edit.\n",
    )
    .unwrap();
    fs::write(runtime.join("notes.rs"), "pub const NOTE: u8 = 0;\n").unwrap();

    let rebuilt = hkc(&dir, &["build"]);

    assert!(rebuilt.status.success(), "{}", stderr(&rebuilt));
    assert!(!runtime.join("plan.rs").exists());
    assert!(runtime.join("notes.rs").is_file());
}

#[test]
fn build_check_ignores_formatting() {
    let dir = fib_project(INSTANCES);

    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let emitted = dir.path().join("src/heka/fib_10.rs");
    let text = fs::read_to_string(&emitted).unwrap();

    fs::write(&emitted, text.replacen("\n\n", "\n\n\n", 1)).unwrap();

    let reformatted = hkc(&dir, &["build", "--check"]);

    assert!(reformatted.status.success(), "{}", stdout(&reformatted));

    let renamed = text.replacen("include_bytes!(\"fib_10_", "include_bytes!(\"fib_11_", 1);

    assert_ne!(renamed, text);

    fs::write(&emitted, renamed).unwrap();

    let changed = hkc(&dir, &["build", "--check"]);

    assert!(!changed.status.success());
    assert!(
        stdout(&changed).ends_with("src/heka/fib_10.rs\n"),
        "{}",
        stdout(&changed)
    );
}

#[test]
fn build_writes_each_distinct_table_once() {
    let dir = locked_project(&[
        ("Cargo.toml", STEPS_INSTANCES),
        ("src/lib.rs", ""),
        ("hk/app/steps.hk", STEPS),
    ]);

    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let steps: Vec<String> = tables(&dir)
        .iter()
        .filter_map(|name| name.strip_suffix(".table"))
        .filter(|name| name.starts_with("app_steps_step_"))
        .map(str::to_ascii_uppercase)
        .collect();

    let step = |instance: &str| {
        let text = contents(&dir, &format!("src/heka/{instance}.rs"));

        steps
            .iter()
            .position(|step| text.contains(&format!("&super::{step},")))
            .unwrap_or_else(|| panic!("{instance} embeds none of {steps:?}:\n{text}"))
    };

    // Three calls leave a padding row in the callee's trace, and
    // the gates that turn it off make another table of the callee.
    assert_eq!(steps.len(), 2, "{steps:?}");
    assert_eq!(step("one"), step("two"));
    assert_ne!(step("two"), step("three"));

    let modules = contents(&dir, "src/heka/mod.rs");

    for step in &steps {
        let embedded = modules.matches(&format!("static {step}: ")).count();

        assert_eq!(embedded, 1, "{modules}");
    }
}

#[test]
fn build_restores_changed_data_files() {
    let dir = fib_project(INSTANCES);
    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let instance = instance_file(&dir, "fib_10");
    let table = format!("src/heka/tables/{}", tables(&dir)[0]);

    for name in [&instance, &table] {
        let path = dir.path().join(name);
        let mut bytes = fs::read(&path).unwrap();

        *bytes.last_mut().unwrap() ^= 1;

        fs::write(path, bytes).unwrap();
    }

    let changed = hkc(&dir, &["build", "--check"]);
    let listed = stdout(&changed);

    assert!(!changed.status.success());
    assert!(listed.contains(&format!("{instance}\n")), "{listed}");
    assert!(listed.contains(&format!("{table}\n")), "{listed}");

    let rebuilt = hkc(&dir, &["build"]);

    assert!(rebuilt.status.success(), "{}", stderr(&rebuilt));
    assert_eq!(stdout(&hkc(&dir, &["build", "--check"])), "");

    fs::write(dir.path().join(&table), "mine\n").unwrap();

    let refused = hkc(&dir, &["build"]);

    assert!(!refused.status.success());
    assert!(
        stderr(&refused).contains(&format!("{table} carries no `@generated by hkc` mark")),
        "{}",
        stderr(&refused)
    );
    assert_eq!(contents(&dir, &table), "mine\n");
}

#[cfg(unix)]
#[test]
fn build_cut_short_keeps_old_package() {
    use std::os::unix::fs::PermissionsExt;

    let dir = fib_project(INSTANCES);
    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let source = dir.path().join("hk/app/fib.hk");
    let tables = dir.path().join("src/heka/tables");
    let instance = instance_file(&dir, "fib_10");

    let package = || {
        [
            "src/heka/fib_10.rs",
            "src/heka/mod.rs",
            &instance,
            "heka.lock",
        ]
        .map(|file| fs::read(dir.path().join(file)).unwrap())
    };

    let old = package();

    fs::write(&source, FIB.replacen("(+% a b)", "(bit-xor a b)", 1)).unwrap();
    fs::set_permissions(&tables, fs::Permissions::from_mode(0o555)).unwrap();

    let cut = hkc(&dir, &["build", "--repin", "fib_10"]);

    fs::set_permissions(&tables, fs::Permissions::from_mode(0o755)).unwrap();

    assert!(!cut.status.success());
    assert!(
        stderr(&cut).contains("/src/heka/tables/"),
        "{}",
        stderr(&cut)
    );
    assert_eq!(package(), old);

    fs::write(&source, FIB).unwrap();

    let left = hkc(&dir, &["build", "--check"]);
    let listed = stdout(&left);

    assert_eq!(listed.lines().count(), 1, "{listed}");
    assert!(listed.ends_with(".instance\n"), "{listed}");

    let rebuilt = hkc(&dir, &["build"]);

    assert!(rebuilt.status.success(), "{}", stderr(&rebuilt));
    assert_eq!(package(), old);
    assert_eq!(stdout(&hkc(&dir, &["build", "--check"])), "");
}

#[test]
fn build_refuses_moved_id() {
    let dir = fib_project(INSTANCES);
    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let lock = contents(&dir, "heka.lock");

    fs::write(
        dir.path().join("hk/app/fib.hk"),
        FIB.replacen("^u32 b 1", "^u32 b 2", 1),
    )
    .unwrap();

    let refused = hkc(&dir, &["build"]);

    assert!(!refused.status.success());
    assert!(
        stderr(&refused).starts_with("error: instance `fib_10` moves its program id from "),
        "{}",
        stderr(&refused)
    );
    assert!(
        stderr(&refused).ends_with("note: `hkc build --repin fib_10` pins the new id\n"),
        "{}",
        stderr(&refused)
    );
    assert_eq!(contents(&dir, "heka.lock"), lock);
}

#[test]
fn build_repins_named_instance() {
    let dir = fib_project(INSTANCES);
    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let lock = contents(&dir, "heka.lock");

    fs::write(
        dir.path().join("hk/app/fib.hk"),
        FIB.replacen("^u32 b 1", "^u32 b 2", 1),
    )
    .unwrap();

    let unknown = hkc(&dir, &["build", "--repin", "fib_11"]);

    assert!(!unknown.status.success());
    assert!(
        stderr(&unknown).starts_with("error: `--repin fib_11` names no instance of "),
        "{}",
        stderr(&unknown)
    );

    let repinned = hkc(&dir, &["build", "--repin", "fib_10"]);

    assert!(repinned.status.success(), "{}", stderr(&repinned));
    assert_ne!(contents(&dir, "heka.lock"), lock);
    assert_eq!(stdout(&hkc(&dir, &["build", "--check"])), "");
}

#[test]
fn build_refuses_old_edition() {
    let dir = fib_project(&INSTANCES.replace("edition = \"2024\"", "edition = \"2021\""));
    let output = hkc(&dir, &["build"]);

    assert!(!output.status.success());
    assert!(
        stderr(&output).ends_with("declares edition 2021, and `hkc build` writes Rust 2024\n"),
        "{}",
        stderr(&output)
    );
    assert!(!dir.path().join("src/heka").exists());
}

#[test]
fn build_keeps_unmarked_file() {
    let dir = fib_project(INSTANCES);
    let written = "pub mod mine;\n";

    fs::create_dir_all(dir.path().join("src/heka")).unwrap();
    fs::write(dir.path().join("src/heka/mod.rs"), written).unwrap();

    let output = hkc(&dir, &["build"]);

    assert!(!output.status.success());
    assert!(
        stderr(&output).contains("src/heka/mod.rs carries no `@generated by hkc` mark"),
        "{}",
        stderr(&output)
    );
    assert_eq!(contents(&dir, "src/heka/mod.rs"), written);
    assert!(!dir.path().join("heka.lock").exists());
}

#[test]
fn build_files_take_umask_mode() {
    use std::os::unix::fs::PermissionsExt;

    let dir = fib_project(INSTANCES);
    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let probe = dir.path().join("probe");

    fs::write(&probe, "").unwrap();

    let mode = |name: &str| {
        let path = dir.path().join(name);

        fs::metadata(path).unwrap().permissions().mode() & 0o777
    };

    assert_eq!(mode("heka.lock"), mode("probe"));
    assert_eq!(mode("src/heka/fib_10.rs"), mode("probe"));
}

#[test]
fn report_names_failing_instance() {
    let dir = fib_project(&INSTANCES.replace("app.fib/fib", "app.fib/nope"));
    let output = hkc(&dir, &["report"]);

    assert!(!output.status.success());
    assert!(
        stderr(&output).ends_with("note: in instance `fib_10`\n"),
        "{}",
        stderr(&output)
    );
}

#[test]
fn test_refuses_unbuilt_package() {
    let dir = fib_project(INSTANCES);
    let output = hkc(&dir, &["test"]);

    assert!(!output.status.success());
    assert!(
        unwarned(&output).starts_with(
            "error: `hkc build` would change these files, and `hkc test` tests them as written:\n"
        ),
        "{}",
        stderr(&output)
    );
    assert!(
        stderr(&output).contains("heka.lock\n"),
        "{}",
        stderr(&output)
    );
    assert!(!dir.path().join("tests").exists());
}

#[test]
fn test_names_missing_dependencies() {
    let dir = fib_project(INSTANCES);
    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let output = hkc(&dir, &["test"]);

    assert!(!output.status.success());
    assert!(
        stderr(&output).ends_with(
            "lacks the dependencies the harness reads: hekate-crypto, hekate-prover-sys, \
             hekate-scribble, hekate-sdk, hekate-testkit, hekate-verifier\n"
        ),
        "{}",
        stderr(&output)
    );
}

#[test]
fn test_refuses_package_without_library() {
    let dir = harnessed(
        INSTANCES,
        &[("src/main.rs", "fn main() {}\n"), ("hk/app/fib.hk", FIB)],
    );

    let output = hkc(&dir, &["test"]);

    assert!(!output.status.success());
    assert!(
        stderr(&output)
            .ends_with("builds no library, which the harness reaches the instances through\n"),
        "{}",
        stderr(&output)
    );
}

#[test]
fn test_refuses_out_outside_library() {
    let manifest = INSTANCES.replacen(
        "\n\n[[package.metadata.heka.instance]]",
        "\n\n[package.metadata.heka]\nout = \"gen\"\n\n[[package.metadata.heka.instance]]",
        1,
    );

    let dir = harnessed(&manifest, &FIB_FILES);
    let output = hkc(&dir, &["test"]);

    assert!(!output.status.success());
    assert!(
        stderr(&output).contains("/gen lies outside the library's root "),
        "{}",
        stderr(&output)
    );
}

#[test]
fn test_refuses_unknown_instance() {
    let dir = harnessed(INSTANCES, &FIB_FILES);
    let output = hkc(&dir, &["test", "--instance", "fib_11"]);

    assert!(!output.status.success());
    assert!(
        unwarned(&output).starts_with("error: `--instance fib_11` names no instance of "),
        "{}",
        stderr(&output)
    );
}

#[test]
fn test_keeps_unmarked_harness() {
    let dir = harnessed(INSTANCES, &FIB_FILES);
    let written = "fn mine() {}\n";

    fs::create_dir_all(dir.path().join("tests")).unwrap();
    fs::write(dir.path().join("tests/heka.rs"), written).unwrap();

    let output = hkc(&dir, &["test"]);

    assert!(!output.status.success());
    assert!(
        stderr(&output).contains("tests/heka.rs carries no `@generated by hkc` mark"),
        "{}",
        stderr(&output)
    );
    assert_eq!(contents(&dir, "tests/heka.rs"), written);
}

#[test]
fn test_needs_accepted_vector() {
    let dir = harnessed(SEVENS, &[("src/lib.rs", ""), ("hk/app/seven.hk", SEVEN)]);
    let output = hkc(&dir, &["test"]);

    assert!(!output.status.success());
    assert!(
        stderr(&output).ends_with(
            "error: the evaluator refuses every vector, and none proves; \
             list one it accepts under `accepted`\nnote: in instance `seven`\n"
        ),
        "{}",
        stderr(&output)
    );
}

#[test]
fn test_refuses_long_vector() {
    let manifest = sevens("accepted = [[\"7\", \"8\"]]\n");
    let dir = harnessed(&manifest, &[("src/lib.rs", ""), ("hk/app/seven.hk", SEVEN)]);
    let output = hkc(&dir, &["test"]);

    assert!(!output.status.success());
    assert!(
        stderr(&output).contains("expected 1 argument, got 2\n"),
        "{}",
        stderr(&output)
    );
    assert!(
        stderr(&output).ends_with("note: in vector [\"7\", \"8\"]\nnote: in instance `seven`\n"),
        "{}",
        stderr(&output)
    );
}

#[test]
fn harness_checks_refused_vectors() {
    let manifest = sevens("accepted = [[\"7\"]]\n");
    let dir = harnessed(&manifest, &[("src/lib.rs", ""), ("hk/app/seven.hk", SEVEN)]);
    let text = printed(&dir);

    assert!(text.contains("\nfn refused<E>("), "{text}");

    // Zeros, ones and four drawn vectors fail `(assert= x 7)`; the
    // instance's own `7` is the seventh test and the one that proves.
    assert_eq!(text.matches("#[test]\nfn seven_").count(), 7, "{text}");
    assert_eq!(text.matches("refused(").count(), 6, "{text}");

    let own = text.split_once("fn seven_6() {").unwrap().1;

    assert!(own.contains("proves("), "{text}");
}

#[test]
fn harness_omits_unused_refusal() {
    let dir = harnessed(INSTANCES, &FIB_FILES);
    let text = printed(&dir);

    assert!(!text.contains("fn refused"), "{text}");
    assert!(text.contains("proves("), "{text}");
}

#[test]
fn harness_pins_lock_id() {
    let dir = harnessed(INSTANCES, &FIB_FILES);
    let text = printed(&dir);

    let lock = contents(&dir, "heka.lock");
    let (_, id) = lock.split_once("program-id = \"").unwrap();
    let (id, _) = id.split_once('"').unwrap();

    assert!(
        text.contains("const HASHER: &str = \"hekate_crypto::"),
        "{text}"
    );
    assert!(text.contains("fib::heka::fib_10::program::<F>()"), "{text}");
    assert!(text.contains(&format!("\"{id}\"")), "{text}");
}

#[test]
fn harness_binds_statics_in_order() {
    let manifest = "[package]\nname = \"shift\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
                    [[package.metadata.heka.instance]]\nname = \"shift\"\n\
                    circuit = \"app.shift/c\"\nstatics = [\"3\"]\naccepted = [[\"5\"]]\n\n\
                    [workspace]\n";
    let shift =
        "(ns app.shift)\n\n(defcircuit c [^:secret ^u32 x ^:static k]\n  (publish (-% x k)))\n";

    let dir = harnessed(manifest, &[("src/lib.rs", ""), ("hk/app/shift.hk", shift)]);
    let text = printed(&dir);

    assert!(
        text.contains("shift::heka::shift::instance::<F>(2)"),
        "{text}"
    );
}

#[test]
fn harness_refuses_zero_divisor() {
    let manifest = "[package]\nname = \"inverse\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
                    [[package.metadata.heka.instance]]\nname = \"inverse\"\n\
                    circuit = \"app.inverse/c\"\n\n[workspace]\n";
    let inverse = "(ns app.inverse)\n\n(defcircuit c [^:secret ^gf8 x]\n  (publish (inv x)))\n";

    let dir = harnessed(
        manifest,
        &[("src/lib.rs", ""), ("hk/app/inverse.hk", inverse)],
    );
    let text = printed(&dir);

    let (_, zeros) = text.split_once("fn inverse_0() {").unwrap();
    let (zeros, _) = zeros.split_once("\n}\n").unwrap();

    assert!(zeros.contains("refused("), "{text}");
}

#[test]
fn test_dedupes_repeated_instance() {
    let dir = harnessed(INSTANCES, &FIB_FILES);

    hkc(
        &dir,
        &["test", "--instance", "fib_10", "--instance", "fib_10"],
    );

    let text = contents(&dir, "tests/heka.rs");

    assert_eq!(text.matches("fn fib_10_0()").count(), 1, "{text}");
}

#[test]
fn test_accepts_rlib_library() {
    let manifest = INSTANCES.replace(
        "\n[workspace]\n",
        "\n[lib]\ncrate-type = [\"rlib\"]\n\n[workspace]\n",
    );

    let dir = harnessed(&manifest, &FIB_FILES);

    assert!(printed(&dir).contains("fn fib_10_0()"));
}

#[test]
fn test_refuses_renamed_dependency() {
    let dir = harnessed(INSTANCES, &FIB_FILES);
    let manifest = contents(&dir, "Cargo.toml").replace(
        "hekate-sdk = { path = \"stubs/hekate-sdk\" }",
        "sdk = { package = \"hekate-sdk\", path = \"stubs/hekate-sdk\" }",
    );

    fs::write(dir.path().join("Cargo.toml"), manifest).unwrap();
    lock(&dir);

    let output = hkc(&dir, &["test"]);

    assert!(!output.status.success());
    assert!(
        stderr(&output).ends_with("lacks the dependencies the harness reads: hekate-sdk\n"),
        "{}",
        stderr(&output)
    );
}

#[test]
fn build_pins_file_static() {
    let dir = file_project("10\n");
    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let pinned = contents(&dir, "heka.lock");
    let ids: Vec<&str> = pinned
        .lines()
        .filter(|line| line.starts_with("program-id = "))
        .collect();

    assert!(
        pinned.contains(&format!(
            "statics = [{{ file = \"statics/ten.hkd\", blake3 = \"{}\" }}]\n",
            blake3::hash(b"10\n").to_hex()
        )),
        "{pinned}"
    );
    assert_eq!(ids.len(), 2);
    assert_eq!(ids[0], ids[1]);

    fs::write(dir.path().join("statics/ten.hkd"), ";; ten\n10\n").unwrap();

    let stale = hkc(&dir, &["build", "--check"]);

    assert!(!stale.status.success());
    assert!(
        stdout(&stale).ends_with("heka.lock\n"),
        "{}",
        stdout(&stale)
    );

    let rebuilt = hkc(&dir, &["build"]);

    assert!(rebuilt.status.success(), "{}", stderr(&rebuilt));

    let repinned = contents(&dir, "heka.lock");
    let kept: Vec<&str> = repinned
        .lines()
        .filter(|line| line.starts_with("program-id = "))
        .collect();

    assert!(
        repinned.contains(blake3::hash(b";; ten\n10\n").to_hex().as_str()),
        "{repinned}"
    );
    assert_eq!(kept, ids);
}

#[test]
fn ir_reads_instance() {
    let dir = file_project("10\n");

    let output = hkc(&dir, &["ir", "--pass", "stage", "--instance", "fib_file"]);

    assert!(output.status.success(), "{}", stderr(&output));

    let (version, rest) = stdout(&output).split_once('\n').unwrap();
    let (files, records) = rest.split_once('\n').unwrap();

    assert_eq!(version, "[:version 1]");
    assert_eq!(files, "[:files [\"app/fib.hk\"]]");
    assert_eq!(records, FIB_RECORDS);

    let unknown = hkc(&dir, &["ir", "--pass", "stage", "--instance", "fib_11"]);

    assert!(!unknown.status.success());
    assert!(
        stderr(&unknown).starts_with("error: `--instance fib_11` names no instance of "),
        "{}",
        stderr(&unknown)
    );
}

#[test]
fn report_names_file_static() {
    let dir = file_project("10\n");

    let output = hkc(&dir, &["report"]);

    assert!(output.status.success(), "{}", stderr(&output));
    assert!(
        stdout(&output).contains("\nfib_file = app.fib/fib { file = \"statics/ten.hkd\" }\n"),
        "{}",
        stdout(&output)
    );
}

#[test]
fn missing_file_static_names_instance() {
    let dir = file_project("10\n");

    fs::remove_file(dir.path().join("statics/ten.hkd")).unwrap();

    for args in [
        &["build"][..],
        &["ir", "--pass", "stage", "--instance", "fib_file"][..],
    ] {
        let output = hkc(&dir, args);
        let text = stderr(&output);

        assert!(!output.status.success(), "{args:?}");
        assert!(
            text.starts_with("error: cannot read static file statics/ten.hkd: "),
            "{text}"
        );
        assert!(text.ends_with("note: in instance `fib_file`\n"), "{text}");
    }
}

#[test]
fn build_pins_runtime() {
    let pinned = format!("={}", heka_rt::VERSION);
    let caret = heka_rt::VERSION.rsplit_once('.').unwrap().0;
    let line = format!("heka-rt = {{ version = \"{pinned}\", path = \"stubs/heka-rt\" }}");

    for (declared, refusal) in [
        (
            format!("heka-rt = {{ version = \"{caret}\", path = \"stubs/heka-rt\" }}"),
            format!("depends on heka-rt ^{caret}, and hkc builds against heka-rt {pinned}\n"),
        ),
        (
            String::new(),
            format!("lacks the dependency heka-rt = \"{pinned}\" its emitted Rust reads\n"),
        ),
    ] {
        let dir = fib_project(INSTANCES);
        let manifest = contents(&dir, "Cargo.toml").replace(&line, &declared);

        fs::write(dir.path().join("Cargo.toml"), manifest).unwrap();
        lock(&dir);

        let output = hkc(&dir, &["build"]);

        assert!(!output.status.success());
        assert!(stderr(&output).ends_with(&refusal), "{}", stderr(&output));
        assert!(!dir.path().join("heka.lock").exists());
    }
}

#[test]
fn build_pins_std() {
    let pinned = format!("={}", heka_std::VERSION);
    let caret = heka_std::VERSION.rsplit_once('.').unwrap().0;

    for (declared, refusal) in [
        (
            format!("heka-std = {{ version = \"{caret}\", path = \"stubs/heka-std\" }}\n"),
            format!(
                "depends on heka-std ^{caret}, and hkc builds against heka-std {pinned}\n\
                 note: in instance `absorb`\n"
            ),
        ),
        (
            String::new(),
            format!(
                "lacks the dependency heka-std = \"{pinned}\" its emitted Rust reads\n\
                 note: in instance `absorb`\n"
            ),
        ),
    ] {
        let dir = project(&[
            ("Cargo.toml", NATIVE_INSTANCES),
            ("src/lib.rs", ""),
            ("hk/app/absorb.hk", ABSORB),
        ]);

        let binding = match declared.is_empty() {
            true => dir.path().join("hk/hekate/keccak.hk"),
            false => {
                let stub = dir.path().join("stubs/heka-std");

                fs::create_dir_all(stub.join("src")).unwrap();
                fs::write(stub.join("src/lib.rs"), "").unwrap();
                fs::write(
                    stub.join("Cargo.toml"),
                    format!(
                        "[package]\nname = \"heka-std\"\nversion = \"{}\"\nedition = \"2024\"\n\n\
                         [package.metadata.heka]\nroot = \"hk\"\n",
                        heka_std::VERSION
                    ),
                )
                .unwrap();

                stub.join("hk/hekate/keccak.hk")
            }
        };

        fs::create_dir_all(binding.parent().unwrap()).unwrap();
        fs::write(binding, BINDING).unwrap();

        let manifest = format!("{}{declared}", contents(&dir, "Cargo.toml"));

        fs::write(dir.path().join("Cargo.toml"), manifest).unwrap();
        lock(&dir);

        let output = hkc(&dir, &["build"]);

        assert!(!output.status.success());
        assert!(stderr(&output).ends_with(&refusal), "{}", stderr(&output));
        assert!(!dir.path().join("heka.lock").exists());
    }
}

#[test]
fn build_records_free_choices() {
    let dir = project(&[
        ("Cargo.toml", GUESS_INSTANCES),
        ("src/lib.rs", ""),
        ("hk/app/guess.hk", GUESS),
    ]);

    lock(&dir);

    let report = hkc(&dir, &["report"]);

    assert!(report.status.success(), "{}", stderr(&report));
    assert!(
        stdout(&report).ends_with("free app.guess/guess app/guess.hk:3:18 1 u32\n"),
        "{}",
        stdout(&report)
    );

    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let lock = contents(&dir, "heka.lock");

    assert!(lock.ends_with("\"\nunsafe-hints = 1\n"));

    for tampered in [
        lock.replace("unsafe-hints = 1", "unsafe-hints = 2"),
        lock.replace("unsafe-hints = 1\n", ""),
    ] {
        fs::write(dir.path().join("heka.lock"), tampered).unwrap();

        assert!(!hkc(&dir, &["build", "--check"]).status.success());
    }

    fs::write(dir.path().join("heka.lock"), &lock).unwrap();

    let second = GUESS.replace("(publish h)", "(publish h) (publish ^:unsafe (hint x))");

    fs::write(dir.path().join("hk/app/guess.hk"), second).unwrap();

    let stale = hkc(&dir, &["build", "--check"]);

    assert!(!stale.status.success());

    let repinned = hkc(&dir, &["build", "--repin", "guess"]);

    assert!(repinned.status.success(), "{}", stderr(&repinned));
    assert!(contents(&dir, "heka.lock").ends_with("\"\nunsafe-hints = 2\n"));
}

#[test]
fn report_counts_free_values() {
    let dir = project(&[
        ("Cargo.toml", FREE_INSTANCES),
        ("src/lib.rs", ""),
        ("hk/app/free.hk", FREE),
    ]);

    lock(&dir);

    let report = hkc(&dir, &["report"]);

    // Two u32 leaves of one vector, a u32 and a gf64 of one map, a u32 in each
    // copy `twice` splices, and one u32 on each of the three rows the recur arm takes.
    assert!(report.status.success(), "{}", stderr(&report));
    assert!(
        stdout(&report).ends_with(
            "free app.free/free app/free.hk:4:19 2 u32\n\
             free app.free/free app/free.hk:5:19 1 u32 1 gf64\n\
             free app.free/free app/free.hk:6:26 2 u32\n\
             free app.free/free app/free.hk:8:37 3 u32\n"
        ),
        "{}",
        stdout(&report)
    );
}

#[test]
fn heka_check_takes_compressions_in_one_row() {
    let dir = project(&[
        ("Cargo.toml", SIZES),
        ("src/lib.rs", ""),
        ("hk/sizes/blake2b.hk", BLAKE2B),
        ("hk/sizes/blake3.hk", BLAKE3),
    ]);

    lock(&dir);

    let built = hkc(&dir, &["build"]);
    assert!(built.status.success(), "{}", stderr(&built));

    let peak = peak_child_bytes();

    assert!(
        peak < 4 << 30,
        "hkc build's largest process peaked at {} MiB: past 4 GiB, hkc and heka-check side by \
         side can pass the 8 GiB a build may take",
        peak >> 20
    );
}

#[test]
fn eval_prints_value_in_namespace() {
    let dir = locked_project(&[
        ("Cargo.toml", MANIFEST),
        ("src/lib.rs", ""),
        ("hk/app/calc.hk", CALC),
        ("hk/app/words.hk", WORDS),
    ]);

    let summed = hkc(&dir, &["eval", "app.calc", "(plus w/two)"]);

    assert!(summed.status.success(), "{}", stderr(&summed));
    assert_eq!(stdout(&summed), "42\n");

    let private = hkc(&dir, &["eval", "app.calc", "base"]);

    assert!(private.status.success(), "{}", stderr(&private));
    assert_eq!(stdout(&private), "40\n");

    let negative = hkc(&dir, &["eval", "app.calc", "-2"]);

    assert!(negative.status.success(), "{}", stderr(&negative));
    assert_eq!(stdout(&negative), "-2\n");
}

#[test]
fn eval_reports_error_with_trace() {
    let dir = locked_project(&[
        ("Cargo.toml", MANIFEST),
        ("src/lib.rs", ""),
        ("hk/app/calc.hk", CALC),
        ("hk/app/words.hk", WORDS),
    ]);

    let calc = fs::canonicalize(dir.path().join("hk/app/calc.hk")).unwrap();
    let failed = hkc(&dir, &["eval", "app.calc", "(plus :k)"]);

    assert!(!failed.status.success());
    assert_eq!(stdout(&failed), "");
    assert_eq!(
        stderr(&failed),
        format!(
            "{}:3:16: error: `+` takes numbers, got keyword\n\
             expression:1:1: note: called from here\n",
            calc.display()
        )
    );

    let opened = hkc(&dir, &["eval", "app.calc", "(ns other) 1"]);

    assert!(!opened.status.success());
    assert_eq!(
        stderr(&opened),
        "expression:1:5: error: an `ns` form opens a namespace, \
         and these forms run in `app.calc`\n"
    );
}

#[test]
fn eval_runs_listed_vectors() {
    let manifest = sevens("accepted = [[\"7\"]]\nrefused = [[\"8\"]]\n");
    let dir = locked_project(&[
        ("Cargo.toml", &manifest),
        ("src/lib.rs", ""),
        ("hk/app/seven.hk", SEVEN),
    ]);

    let seven = fs::canonicalize(dir.path().join("hk/app/seven.hk")).unwrap();
    let output = hkc(&dir, &["eval"]);

    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        format!(
            "instance `seven`\n  \
             accepted 0, [\"7\"]: accepted, as listed\n  \
             refused 0, [\"8\"]: refused, as listed\n    \
             {}:4:3: error: `assert=` failed: the values differ\n",
            seven.display()
        )
    );
}

#[test]
fn eval_fails_on_departing_vectors() {
    let manifest = sevens("accepted = [[\"8\"]]\nrefused = [[\"7\"]]\n");
    let dir = locked_project(&[
        ("Cargo.toml", &manifest),
        ("src/lib.rs", ""),
        ("hk/app/seven.hk", SEVEN),
    ]);

    let output = hkc(&dir, &["eval", "--instance", "seven"]);
    let report = stdout(&output);

    assert!(!output.status.success());
    assert!(
        report.contains("accepted 0, [\"8\"]: refused, where the manifest lists it accepted\n"),
        "{report}"
    );
    assert!(report.contains("note: left:  (as u32 8)\n"), "{report}");
    assert!(
        report.contains("refused 0, [\"7\"]: accepted, where the manifest lists it refused\n"),
        "{report}"
    );
    assert_eq!(
        stderr(&output),
        "error: 2 listed vectors depart from their listings\n"
    );
}

#[test]
fn eval_reads_vector_files() {
    let manifest = sevens(
        "accepted = { file = \"vectors/seven.hkd\" }\nrefused = { file = \"vectors/eight.hkd\" }\n",
    );

    let dir = locked_project(&[
        ("Cargo.toml", &manifest),
        ("src/lib.rs", ""),
        ("hk/app/seven.hk", SEVEN),
        ("vectors/seven.hkd", "[[7] [(+ 3 4)]]\n"),
        ("vectors/eight.hkd", "[[8]]\n"),
    ]);

    let seven = fs::canonicalize(dir.path().join("hk/app/seven.hk")).unwrap();
    let output = hkc(&dir, &["eval"]);

    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        format!(
            "instance `seven`\n  \
             accepted 0, vectors/seven.hkd, vector 0: accepted, as listed\n  \
             accepted 1, vectors/seven.hkd, vector 1: accepted, as listed\n  \
             refused 0, vectors/eight.hkd, vector 0: refused, as listed\n    \
             {}:4:3: error: `assert=` failed: the values differ\n",
            seven.display()
        )
    );
}

#[test]
fn eval_loads_what_vector_requires() {
    let dir = locked_project(&[
        ("Cargo.toml", PAYS),
        ("src/lib.rs", ""),
        ("hk/app/pay.hk", PAY),
        ("hk/app/keys.hk", KEYS),
    ]);

    let output = hkc(&dir, &["eval"]);

    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "instance `pay`\n  \
         accepted 0, [\"(ns v (:require [app.keys :as k])) k/x\"]: accepted, as listed\n  \
         accepted 1, [\"(ns v (:require [app.keys :as k])) (inc 6)\"]: accepted, as listed\n"
    );
}

#[test]
fn manifest_refuses_vectors_key() {
    let manifest = sevens("vectors = [[\"7\"]]\n");
    let dir = locked_project(&[
        ("Cargo.toml", &manifest),
        ("src/lib.rs", ""),
        ("hk/app/seven.hk", SEVEN),
    ]);

    let output = hkc(&dir, &["eval"]);

    assert!(!output.status.success());
    assert!(
        stderr(&output).contains("unknown field `vectors`"),
        "{}",
        stderr(&output)
    );
}

#[test]
fn test_holds_accepted_listing() {
    let dir = harnessed(
        &sevens("accepted = [[\"8\"]]\n"),
        &[("src/lib.rs", ""), ("hk/app/seven.hk", SEVEN)],
    );
    let seven = fs::canonicalize(dir.path().join("hk/app/seven.hk")).unwrap();
    let seven = seven.display();
    let output = hkc(&dir, &["test"]);

    assert!(!output.status.success());
    assert_eq!(
        unwarned(&output),
        format!(
            "error: the evaluator refuses `accepted` vector 0, [\"8\"]\n\
             {seven}:4:3: error: `assert=` failed: the values differ\n\
             {seven}:4:3: note: left:  (as u32 8)\n\
             {seven}:4:3: note: right: 7\n\
             note: in instance `seven`\n"
        )
    );
    assert!(!dir.path().join("tests/heka.rs").exists());
}

#[test]
fn test_holds_refused_listing() {
    let dir = harnessed(
        &sevens("refused = [[\"7\"]]\n"),
        &[("src/lib.rs", ""), ("hk/app/seven.hk", SEVEN)],
    );
    let output = hkc(&dir, &["test"]);

    assert!(!output.status.success());
    assert_eq!(
        unwarned(&output),
        "error: the evaluator accepts `refused` vector 0, [\"7\"]\n\
         note: in instance `seven`\n"
    );
    assert!(!dir.path().join("tests/heka.rs").exists());
}

#[test]
fn eval_refuses_vector_in_program_namespace() {
    let manifest = sevens("accepted = { file = \"vectors/seven.hkd\" }\n");

    let dir = locked_project(&[
        ("Cargo.toml", &manifest),
        ("src/lib.rs", ""),
        ("hk/app/seven.hk", SEVEN),
        ("vectors/seven.hkd", "(ns app.seven)\n[[7]]\n"),
    ]);

    let vectors = fs::canonicalize(dir.path().join("vectors/seven.hkd")).unwrap();
    let output = hkc(&dir, &["eval"]);

    assert!(!output.status.success());
    assert_eq!(stdout(&output), "");
    assert_eq!(
        stderr(&output),
        format!(
            "{}:1:5: error: vector opens a namespace of its own, and `app.seven` is module of \
             package `seven`\nnote: in instance `seven`\n",
            vectors.display()
        )
    );
}

#[test]
fn eval_refuses_vector_in_unloaded_module() {
    let manifest = sevens("accepted = [[\"(ns app.words) 7\"]]\n");

    let dir = locked_project(&[
        ("Cargo.toml", &manifest),
        ("src/lib.rs", ""),
        ("hk/app/seven.hk", SEVEN),
        ("hk/app/words.hk", WORDS),
    ]);

    let output = hkc(&dir, &["eval"]);

    assert!(!output.status.success());
    assert_eq!(
        stderr(&output),
        "accepted vector 0, input 0:1:5: error: vector opens a namespace of its own, and \
         `app.words` is module of package `seven`\nnote: in instance `seven`\n"
    );
}

#[test]
fn eval_refuses_package_without_instances() {
    let dir = locked_project(&[("Cargo.toml", MANIFEST), ("src/lib.rs", "")]);
    let output = hkc(&dir, &["eval"]);
    let refusal = stderr(&output);

    assert!(!output.status.success());
    assert!(refusal.starts_with("error: "), "{refusal}");
    assert!(
        refusal.ends_with("Cargo.toml lists no `[[package.metadata.heka.instance]]`\n"),
        "{refusal}"
    );
}

#[test]
fn eval_reports_instances_past_failure() {
    let manifest = sevens("accepted = [[\"7\"]]\n").replacen(
        "[workspace]",
        "[[package.metadata.heka.instance]]\nname = \"lost\"\n\
         circuit = \"app.seven/seven\"\naccepted = { file = \"vectors/lost.hkd\" }\n\n\
         [workspace]",
        1,
    );

    let dir = locked_project(&[
        ("Cargo.toml", &manifest),
        ("src/lib.rs", ""),
        ("hk/app/seven.hk", SEVEN),
    ]);

    let output = hkc(&dir, &["eval"]);
    let failure = stderr(&output);

    assert!(!output.status.success());
    assert_eq!(
        stdout(&output),
        "instance `seven`\n  accepted 0, [\"7\"]: accepted, as listed\n"
    );
    assert!(
        failure.starts_with("error: cannot read vector file vectors/lost.hkd: "),
        "{failure}"
    );
    assert!(failure.ends_with("note: in instance `lost`\n"), "{failure}");
}

#[test]
fn eval_fails_on_vector_it_cannot_run() {
    let manifest = sevens("refused = [[\"7\", \"8\"]]\n");

    let dir = locked_project(&[
        ("Cargo.toml", &manifest),
        ("src/lib.rs", ""),
        ("hk/app/seven.hk", SEVEN),
    ]);

    let seven = fs::canonicalize(dir.path().join("hk/app/seven.hk")).unwrap();
    let output = hkc(&dir, &["eval"]);

    assert!(!output.status.success());
    assert_eq!(
        stdout(&output),
        format!(
            "instance `seven`\n  \
             refused 0, [\"7\", \"8\"]: the evaluator cannot run it\n    \
             {}:3:1: error: expected 1 argument, got 2\n",
            seven.display()
        )
    );
    assert_eq!(
        stderr(&output),
        "error: 1 listed vector departs from its listing\n"
    );
}
