// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fs;
use std::process::{Command, Output};

use tempfile::TempDir;

const LOOSE: &str = "(defn f [x]\n(g x))\n";
const CANONICAL: &str = "(defn f [x]\n  (g x))\n";

fn project(files: &[(&str, &str)]) -> TempDir {
    let dir = tempfile::tempdir().unwrap();

    for (name, text) in files {
        let path = dir.path().join(name);

        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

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
