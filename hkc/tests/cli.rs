// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fs;
use std::process::{Command, Output};

use tempfile::TempDir;

const LOOSE: &str = "(defn f [x]\n(g x))\n";
const CANONICAL: &str = "(defn f [x]\n  (g x))\n";

const FIB: &str = include_str!("programs/examples/fib.hk");

const MANIFEST: &str =
    "[package]\nname = \"fib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[workspace]\n";

const INSTANCES: &str = "[package]\nname = \"fib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
                         [[package.metadata.heka.instance]]\nname = \"fib_10\"\n\
                         circuit = \"examples.fib/fib\"\nstatics = [\"10\"]\n\n[workspace]\n";

const FIB_RECORDS: &str = "[:consts [(as u32 0) (as u32 1)]]\n\
                           [:column bit 0 (cadence 1 10 0 [1])]\n\
                           [:column bit 0 (sparse [10] [1])]\n\
                           [:table examples.fib/fib :args]\n\
                           [0 state u32 :witness [] [0 251 252] [:state a [0 251 252]]]\n\
                           [1 state u32 :witness [] [0 261 262] [:state b [0 261 262]]]\n\
                           [2 (prim +%) u32 :witness [0 1] [0 305 313] [:state a [0 251 252]]]\n\
                           [:loop [0 3] nil :every 10 1 [0 234 334] [[0 (c 0)] [1 (c 1)]] \
                           [[(marked 0) [1 2]]] [1]]\n\
                           [:effect :publish [1] 0 (marked 1) 3 [0 321 332] 0]\n";

fn project(files: &[(&str, &str)]) -> TempDir {
    let dir = tempfile::tempdir().unwrap();

    for (name, text) in files {
        let path = dir.path().join(name);

        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    dir
}

fn fib_project(manifest: &str) -> TempDir {
    let dir = project(&[
        ("Cargo.toml", manifest),
        ("src/lib.rs", ""),
        ("hk/examples/fib.hk", FIB),
    ]);

    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());

    let locked = Command::new(cargo)
        .args(["generate-lockfile", "--offline"])
        .current_dir(dir.path())
        .output()
        .unwrap();

    assert!(locked.status.success(), "{}", stderr(&locked));

    dir
}

fn hkc(dir: &TempDir, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_hkc"))
        .args(args)
        .current_dir(dir.path())
        .output()
        .unwrap()
}

fn contents(dir: &TempDir, name: &str) -> String {
    fs::read_to_string(dir.path().join(name)).unwrap()
}

fn stdout(output: &Output) -> &str {
    std::str::from_utf8(&output.stdout).unwrap()
}

fn stderr(output: &Output) -> &str {
    std::str::from_utf8(&output.stderr).unwrap()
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

    let output = hkc(&dir, &["ir", "--pass", "stage", "examples.fib/fib", "10"]);
    let (files, records) = stdout(&output).split_once('\n').unwrap();

    assert!(output.status.success(), "{}", stderr(&output));
    assert!(files.ends_with("/hk/examples/fib.hk\"]]"), "{files}");
    assert_eq!(records, FIB_RECORDS);
}

#[test]
fn ir_prints_checked_fib_loops() {
    let dir = fib_project(MANIFEST);

    let output = hkc(&dir, &["ir", "--pass", "check", "examples.fib/fib", "10"]);
    let text = stdout(&output);

    assert!(output.status.success(), "{}", stderr(&output));
    assert!(text.starts_with("table "), "{text}");
    assert!(
        text.contains(
            "/hk/examples/fib.hk:8:3\n  i integer fixed\n  a u32 witness\n  b u32 witness\n  \
             recur when "
        ),
        "{text}"
    );
    assert!(
        text.ends_with("/hk/examples/fib.hk:9:9\n  exit u32\n"),
        "{text}"
    );
}

#[test]
fn ir_prints_fib_schedule() {
    let dir = fib_project(MANIFEST);

    let output = hkc(
        &dir,
        &["ir", "--pass", "schedule", "examples.fib/fib", "10"],
    );

    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "[:table examples.fib/fib 11 1 16]\n[:loop 0 1 11]\n"
    );
}

#[test]
fn ir_prints_fib_layout() {
    let dir = fib_project(MANIFEST);

    let output = hkc(&dir, &["ir", "--pass", "layout", "examples.fib/fib", "10"]);

    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "[:table examples.fib/fib 13 4 99]\n\
         [:expand-bits 2 b32 [0 u32 :both] [1 u32 :both]]\n\
         [:expand-bits 1 b32 [2 :cells 31] [:tail 1]]\n\
         [:reuse-pass-through 0 2]\n\
         [:control-bits 1 [:gate [nil :every 0 14]]]\n"
    );
}

#[test]
fn ir_prints_fib_assembly() {
    let dir = fib_project(MANIFEST);

    let output = hkc(
        &dir,
        &["ir", "--pass", "assembly", "examples.fib/fib", "10"],
    );
    let text = stdout(&output);

    assert!(output.status.success(), "{}", stderr(&output));
    assert!(
        text.starts_with("[:table examples.fib/fib 11 1 16]\n"),
        "{text}"
    );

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
fn report_prints_tables() {
    let dir = fib_project(INSTANCES);

    let output = hkc(&dir, &["report"]);

    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        stdout(&output),
        "fib_10 = examples.fib/fib 10\n\
         examples.fib/fib: 11 rows of 16, 13 bytes per row\n  \
         expand-bits 2 B32: a, b\n  \
         expand-bits 1 B32: +% examples/fib.hk:10:24 cells 31, tail 1\n  \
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
    assert!(dir.path().join("src/heka/rt/fill.rs").is_file());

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
fn build_names_failing_instance() {
    let dir = fib_project(
        "[package]\nname = \"fib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
         [[package.metadata.heka.instance]]\nname = \"fib_10\"\n\
         circuit = \"examples.fib/fib\"\nstatics = [\"10\"]\n\n\
         [[package.metadata.heka.instance]]\nname = \"unknown\"\n\
         circuit = \"examples.fib/nope\"\n\n[workspace]\n",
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
         circuit = \"examples.fib/fib\"\nstatics = [\"11\"]\n\n[workspace]\n",
    );

    let dir = fib_project(&two);
    let heka = dir.path().join("src/heka");

    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));
    assert!(heka.join("fib_11.rs").is_file());

    fs::write(heka.join("notes.rs"), "pub const NOTE: u8 = 0;\n").unwrap();
    fs::write(dir.path().join("Cargo.toml"), INSTANCES).unwrap();

    let stale = hkc(&dir, &["build", "--check"]);

    assert!(!stale.status.success());
    assert!(
        stdout(&stale).contains("src/heka/fib_11.rs\n"),
        "{}",
        stdout(&stale)
    );

    let rebuilt = hkc(&dir, &["build"]);

    assert!(rebuilt.status.success(), "{}", stderr(&rebuilt));
    assert!(!heka.join("fib_11.rs").exists());
    assert!(heka.join("notes.rs").is_file());
    assert_eq!(stdout(&hkc(&dir, &["build", "--check"])), "");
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

    let renamed = text.replacen(
        "Circuit::new(\"examples.fib/fib\"",
        "Circuit::new(\"examples.fib/fob\"",
        1,
    );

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
fn build_refuses_moved_id() {
    let dir = fib_project(INSTANCES);
    let built = hkc(&dir, &["build"]);

    assert!(built.status.success(), "{}", stderr(&built));

    let lock = contents(&dir, "heka.lock");

    fs::write(
        dir.path().join("hk/examples/fib.hk"),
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
        dir.path().join("hk/examples/fib.hk"),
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
    let dir = fib_project(&INSTANCES.replace("examples.fib/fib", "examples.fib/nope"));
    let output = hkc(&dir, &["report"]);

    assert!(!output.status.success());
    assert!(
        stderr(&output).ends_with("note: in instance `fib_10`\n"),
        "{}",
        stderr(&output)
    );
}
