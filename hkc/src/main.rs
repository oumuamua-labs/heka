// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand, ValueEnum};
use hkc::diag::Diagnostic;
use hkc::eval::{Interpreter, Limits};
use hkc::fmt::format;
use hkc::project::Project;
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

    /// Prints the circuit `namespace/name` after one compiler pass.
    Ir {
        /// The pass whose result is printed.
        #[arg(long, value_enum)]
        pass: Pass,

        /// The Cargo manifest of the package the circuit belongs to.
        #[arg(long, default_value = "Cargo.toml")]
        manifest_path: PathBuf,

        /// The circuit, as `namespace/name`.
        circuit: String,

        /// Its static arguments in parameter order,
        /// each evaluated as Heka source.
        statics: Vec<String>,
    },
}

/// The compiler pass `ir` prints.
#[derive(Clone, Copy, ValueEnum)]
enum Pass {
    /// The loops the check found.
    Check,

    /// The staged graph.
    Stage,

    /// The rows of every table and the ranks of every call.
    Schedule,

    /// The columns of every table and the
    /// expander entries that commit them.
    Layout,

    /// The roots, fixed columns, boundaries and
    /// public slots of every table, each root's degree.
    Assembly,
}

fn main() -> ExitCode {
    match Cli::parse().command {
        Command::Fmt { check, paths } => format_paths(check, &paths),
        Command::Ir {
            pass,
            manifest_path,
            circuit,
            statics,
        } => print_pass(pass, &manifest_path, &circuit, &statics),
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

fn print_pass(pass: Pass, manifest: &Path, circuit: &str, statics: &[String]) -> ExitCode {
    let text = match pass_text(pass, manifest, circuit, statics) {
        Ok(text) => text,
        Err(message) => {
            eprint!("{message}");
            return ExitCode::FAILURE;
        }
    };

    match io::stdout().lock().write_all(text.as_bytes()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: cannot write to stdout: {error}");

            ExitCode::FAILURE
        }
    }
}

fn pass_text(
    pass: Pass,
    manifest: &Path,
    circuit: &str,
    statics: &[String],
) -> Result<String, String> {
    let mut sources = SourceMap::default();

    let shown =
        |diagnostic: Diagnostic, sources: &SourceMap| diagnostic.display(sources).to_string();

    let Some((namespace, _)) = circuit.split_once('/') else {
        return Err(format!(
            "error: circuit `{circuit}` needs its namespace, as `namespace/name`\n"
        ));
    };

    let project = Project::discover(manifest).map_err(|diagnostic| shown(diagnostic, &sources))?;

    let mut interp =
        Interpreter::new(Limits::default()).map_err(|diagnostic| shown(diagnostic, &sources))?;

    project
        .load_namespace(&mut interp, &mut sources, namespace)
        .map_err(|diagnostic| shown(diagnostic, &sources))?;

    let mut values = Vec::with_capacity(statics.len());
    for (at, text) in statics.iter().enumerate() {
        let file = sources
            .load(&format!("static {}", at + 1), text.as_bytes().to_vec())
            .map_err(|diagnostic| shown(diagnostic, &sources))?;
        let value = interp
            .load(&sources, file)
            .map_err(|diagnostic| shown(diagnostic, &sources))?;

        values.push(value);
    }

    let text = match pass {
        Pass::Check => interp
            .check(circuit, &values)
            .map(|checked| checked.render(&sources).to_string()),
        Pass::Stage => interp
            .stage(circuit, &values)
            .and_then(|staged| staged.render(&interp, &sources)),
        Pass::Schedule => interp
            .schedule(circuit, &values)
            .map(|schedule| schedule.render(&interp).to_string()),
        Pass::Layout => interp
            .layout(circuit, &values)
            .map(|layout| layout.render(&interp).to_string()),
        Pass::Assembly => interp
            .assemble(&sources, circuit, &values)
            .map(|assembly| assembly.render().to_string()),
    };

    text.map_err(|diagnostic| shown(diagnostic, &sources))
}
