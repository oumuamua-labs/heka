// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand};
use hkc::fmt::format;
use hkc::source::SourceMap;
use tempfile::NamedTempFile;

#[derive(Parser)]
#[command(name = "hkc", version, about)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Rewrites Heka files in the canonical layout.
    Fmt {
        /// Lists the files that are not in the canonical layout, changing none.
        #[arg(long)]
        check: bool,

        /// Files to format; a directory stands for every .hk file
        /// under it, skipping target and hidden files and directories.
        #[arg(default_value = ".")]
        paths: Vec<PathBuf>,
    },
}

fn main() -> ExitCode {
    match Cli::parse().command {
        Command::Fmt { check, paths } => format_paths(check, &paths),
    }
}

fn format_paths(check: bool, paths: &[PathBuf]) -> ExitCode {
    let mut files = Vec::new();
    let mut failed = false;

    for path in paths {
        failed |= !collect(path, &mut files);
    }

    files.sort();
    files.dedup();

    let mut stdout = io::stdout().lock();
    let mut unformatted = false;

    for path in &files {
        match format_file(path, check) {
            Ok(false) => {}
            Ok(true) if check => {
                unformatted = true;

                if let Err(error) = writeln!(stdout, "{}", path.display()) {
                    eprintln!("error: cannot write to stdout: {error}");
                    return ExitCode::FAILURE;
                }
            }
            Ok(true) => {}
            Err(message) => {
                eprint!("{message}");

                failed = true;
            }
        }
    }

    if failed || unformatted {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn format_file(path: &Path, check: bool) -> Result<bool, String> {
    let name = path.display().to_string();
    let bytes = fs::read(path).map_err(|error| format!("error: {name}: {error}\n"))?;

    let mut sources = SourceMap::default();

    let file = sources
        .load(&name, bytes)
        .map_err(|diagnostic| diagnostic.display(&sources).to_string())?;

    let text =
        format(&sources, file).map_err(|diagnostic| diagnostic.display(&sources).to_string())?;

    if text == sources.text(file) {
        return Ok(false);
    }

    if !check {
        write(path, &text).map_err(|error| format!("error: {name}: {error}\n"))?;
    }

    Ok(true)
}

fn write(path: &Path, text: &str) -> io::Result<()> {
    let target = fs::canonicalize(path)?;
    let permissions = fs::metadata(&target)?.permissions();

    let Some(directory) = target.parent() else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "the path names no file",
        ));
    };

    let mut temp = NamedTempFile::new_in(directory)?;

    temp.write_all(text.as_bytes())?;
    temp.as_file().set_permissions(permissions)?;
    temp.as_file().sync_all()?;
    temp.persist(&target)?;

    Ok(())
}

fn collect(path: &Path, files: &mut Vec<PathBuf>) -> bool {
    match fs::metadata(path) {
        Ok(metadata) if metadata.is_dir() => walk(path, files),
        Ok(_) => {
            files.push(path.to_path_buf());
            true
        }
        Err(error) => {
            eprintln!("error: {}: {error}", path.display());
            false
        }
    }
}

fn walk(directory: &Path, files: &mut Vec<PathBuf>) -> bool {
    let entries = match fs::read_dir(directory) {
        Ok(entries) => entries,
        Err(error) => {
            eprintln!("error: {}: {error}", directory.display());
            return false;
        }
    };

    let mut complete = true;
    for entry in entries {
        let entry = match entry {
            Ok(entry) => entry,
            Err(error) => {
                eprintln!("error: {}: {error}", directory.display());

                complete = false;

                continue;
            }
        };

        let path = entry.path();
        let name = entry.file_name();

        if name == "target" || name.as_encoded_bytes().starts_with(b".") {
            continue;
        }

        match entry.file_type() {
            Ok(kind) if kind.is_dir() => complete &= walk(&path, files),
            Ok(kind) if kind.is_file() && path.extension().is_some_and(|ext| ext == "hk") => {
                files.push(path);
            }
            Ok(_) => {}
            Err(error) => {
                eprintln!("error: {}: {error}", path.display());
                complete = false;
            }
        }
    }

    complete
}
