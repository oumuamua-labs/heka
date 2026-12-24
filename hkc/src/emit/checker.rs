// SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
// SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
// SPDX-License-Identifier: MIT OR Apache-2.0

use std::env;
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

use sha2::{Digest, Sha256};
use tempfile::{NamedTempFile, TempDir};

const PINS: &str = include_str!("../../checker.txt");

const FINGERPRINTS: &[u8] = include_bytes!("../../../formal/fingerprints.txt");

const STATEMENT: &str = "statement";

const HEKATE: &str = "hekate";

const VARIABLE: &str = "HEKA_CHECK";

const UNPINNED: &str = "HEKA_CHECK_UNPINNED";

const ACCEPTED: &str = "accepted";

const DIGITS: &[u8; 16] = b"0123456789abcdef";

const RELEASES: &str = "https://releases.oumuamua.dev/heka/heka-check";

const VERSION: &str = env!("CARGO_PKG_VERSION");

const CURL: [&str; 19] = [
    "--fail",
    "--silent",
    "--show-error",
    "--location",
    "--proto",
    "=https",
    "--proto-redir",
    "=https",
    "--tlsv1.2",
    "--retry",
    "2",
    "--connect-timeout",
    "15",
    "--speed-limit",
    "1024",
    "--speed-time",
    "60",
    "--max-filesize",
    "536870912",
];

const UNSET: &str = "note: without HEKA_CHECK, hkc downloads the build it pins\n";

const SOURCE: &str = "note: HEKA_CHECK names a heka-check that `lake build heka-check` \
                      builds in heka's formal/, which hkc takes instead of a download\n";

const REPIN: &str = "note: formal/tools/reproducible.sh builds heka-check twice and \
                     names the lines hkc/checker.txt lacks\n";

const FEATURE: &str = "note: hkc built with `--features unpinned-checker` runs \
                       whichever heka-check HEKA_CHECK_UNPINNED names, off hkc's pin\n";

/// Pinned heka-check builds, by platform, and the statement
/// fingerprints and hekate model they come from, which hkc
/// runs unless `HEKA_CHECK_UNPINNED` names a local build.
pub(super) struct Builds {
    statement: &'static str,
    platforms: Vec<(&'static str, &'static str)>,
    digest: String,
}

impl Builds {
    /// Reads the pins of `hkc/checker.txt`.
    ///
    /// # Errors
    /// A malformed or repeated line, or a missing pin.
    pub(super) fn load() -> Result<Self, String> {
        let mut statement = None;
        let mut hekate = None;
        let mut platforms: Vec<(&str, &str)> = Vec::new();

        for (index, line) in PINS.lines().enumerate() {
            let Some((digest, name)) = line
                .split_once(' ')
                .filter(|&(digest, name)| sha256_hex(digest) && !name.contains(' '))
            else {
                return Err(format!(
                    "error: hkc/checker.txt line {} is not a SHA-256 and the name it pins\n",
                    index + 1
                ));
            };

            let twice = match name {
                STATEMENT => statement.replace(digest).is_some(),
                HEKATE => hekate.replace(digest).is_some(),
                platform => {
                    let seen = platforms.iter().any(|&(_, seen)| seen == platform);

                    platforms.push((digest, platform));

                    seen
                }
            };

            if twice {
                return Err(format!("error: hkc/checker.txt pins {name} twice\n"));
            }
        }

        if hekate.is_none() {
            return Err(format!(
                "error: hkc/checker.txt pins no hekate model\n{REPIN}"
            ));
        }

        let Some(statement) = statement else {
            return Err(format!(
                "error: hkc/checker.txt pins no statement fingerprints\n{REPIN}"
            ));
        };

        Ok(Self {
            statement,
            platforms,
            digest: sha256(PINS.as_bytes()),
        })
    }

    /// Holds the pinned builds to the statement
    /// fingerprints hkc embeds, which they come from.
    ///
    /// # Errors
    /// The pins name other statement fingerprints.
    pub(super) fn held(&self) -> Result<(), String> {
        let fingerprints = fingerprints();

        if self.statement != fingerprints {
            return Err(format!(
                "error: hkc/checker.txt pins heka-check built from statement fingerprints \
                 {}, and formal/fingerprints.txt hashes to {fingerprints}\n{REPIN}",
                self.statement
            ));
        }

        Ok(())
    }

    /// SHA-256 of `hkc/checker.txt`, which names
    /// the checker the same on every platform.
    pub(super) fn digest(&self) -> &str {
        &self.digest
    }

    fn pinned(&self, platform: &str) -> Option<&'static str> {
        self.platforms
            .iter()
            .find(|&&(_, name)| name == platform)
            .map(|&(digest, _)| digest)
    }

    fn names(&self) -> String {
        let names: Vec<&str> = self.platforms.iter().map(|&(_, name)| name).collect();

        names.join(", ")
    }
}

/// heka-check hkc runs, the pinned build kept in its cache or
/// a copy of the local build `HEKA_CHECK_UNPINNED` names, and
/// the private directory each instance's inputs go to.
pub(super) struct Checker {
    path: PathBuf,
    scratch: TempDir,
}

impl Checker {
    /// Keeps the pinned build in hkc's cache, to run it there.
    ///
    /// # Errors
    /// No build pinned for this platform, HOME unset,
    /// a failed download, or a file other than the pin.
    pub(super) fn locate(builds: &Builds) -> Result<Self, String> {
        let platform = format!("{}-{}", env::consts::ARCH, env::consts::OS);

        let Some(pinned) = builds.pinned(&platform) else {
            return Err(format!(
                "error: hkc pins no heka-check for {platform}, only for {}\n{REPIN}",
                builds.names()
            ));
        };

        let cache = created_cache()?;

        let path = cache.join(format!("heka-check-{pinned}"));
        let kept = holds(&path, pinned)?;

        match env::var_os(VARIABLE) {
            Some(named) => taken(Path::new(&named), pinned, &platform, kept, &cache, &path)?,
            None if kept => {}
            None => fetched(pinned, &platform, &cache, &path)?,
        }

        let scratch = tempfile::tempdir().map_err(|error| {
            format!("error: cannot make a directory for heka-check's input: {error}\n")
        })?;

        Ok(Self { path, scratch })
    }

    /// Runs a copy, in hkc's cache, of the build `unpinned` names.
    ///
    /// # Errors
    /// HOME unset, the copy fails, or the file changed
    /// since `hkc build` hashed it for the lock.
    pub(super) fn unpinned(unpinned: &Unpinned) -> Result<Self, String> {
        let cache = created_cache()?;

        let scratch = tempfile::tempdir_in(&cache).map_err(|error| {
            format!(
                "error: cannot make directory for heka-check in {}: {error}\n",
                cache.display()
            )
        })?;

        let (copy, actual) = copied(&unpinned.path, UNPINNED, scratch.path())?;

        if actual != unpinned.sha256 {
            return Err(format!(
                "error: heka-check at {} hashed to {} for heka.lock and to {actual} \
                 when copied to run, changing while hkc built\n",
                unpinned.path.display(),
                unpinned.sha256
            ));
        }

        let path = scratch.path().join("heka-check");

        keep(copy, &path)?;

        Ok(Self { path, scratch })
    }

    /// Runs heka-check on one instance's staged
    /// graph, preimage and certificate.
    ///
    /// # Errors
    /// The three cannot be written, or heka-check
    /// cannot run, refuses the instance or fails on it.
    pub(super) fn check(
        &self,
        instance: &str,
        stage: &[u8],
        preimage: &[u8],
        certificate: &[u8],
    ) -> Result<(), String> {
        let mut inputs = Vec::with_capacity(3);

        for (extension, bytes) in [
            ("stage", stage),
            ("preimage", preimage),
            ("certificate", certificate),
        ] {
            let input = self.scratch.path().join(format!("{instance}.{extension}"));

            fs::write(&input, bytes)
                .map_err(|error| format!("error: cannot write {}: {error}\n", input.display()))?;

            inputs.push(input);
        }

        // A panic marks a broken invariant of the checker, which
        // aborting reports where its default value would hide it.
        let output = Command::new(&self.path)
            .args(&inputs)
            .env("LEAN_ABORT_ON_PANIC", "1")
            .output()
            .map_err(|error| {
                format!(
                    "error: cannot run heka-check at {}: {error}\n",
                    self.path.display()
                )
            })?;

        let said = String::from_utf8_lossy(&output.stderr);

        match output.status.code() {
            Some(0) => Ok(()),
            Some(1) => Err(format!(
                "error: heka-check refuses instance `{instance}`\n{}\n",
                said.trim_end()
            )),
            _ => Err(format!(
                "error: heka-check fails on instance `{instance}`, {}\n{}\n",
                output.status,
                said.trim_end()
            )),
        }
    }
}

/// Local heka-check `HEKA_CHECK_UNPINNED` names, run
/// off the pin, with the SHA-256 the lock records of it.
pub(super) struct Unpinned {
    path: PathBuf,
    sha256: String,
}

impl Unpinned {
    /// Hashes the build `HEKA_CHECK_UNPINNED` names,
    /// none where the variable is unset.
    ///
    /// # Errors
    /// The variable set in an hkc built without the
    /// `unpinned-checker` feature or set beside
    /// `HEKA_CHECK`, or the file it names unreadable.
    pub(super) fn named() -> Result<Option<Self>, String> {
        let named = unpinned(
            cfg!(feature = "unpinned-checker"),
            env::var_os(VARIABLE).is_some(),
            env::var_os(UNPINNED).map(PathBuf::from),
        )?;

        let Some(path) = named else {
            return Ok(None);
        };

        let sha256 = file_sha256(&path).map_err(|error| unreadable(&path, UNPINNED, &error))?;

        Ok(Some(Self { path, sha256 }))
    }

    /// Checker the lock records for each entry this build checks.
    pub(super) fn recorded(&self) -> String {
        format!("unpinned {}", self.sha256)
    }

    /// Warning each `hkc build` that runs this build prints.
    pub(super) fn warning(&self) -> String {
        format!(
            "warning: {UNPINNED} names heka-check at {}, SHA-256 {}, which runs off hkc's pin \
             for local development, and heka.lock records each entry it checks as unpinned\n",
            self.path.display(),
            self.sha256
        )
    }
}

/// SHA-256 of the statement fingerprints hkc embeds,
/// which each lock entry records.
pub(super) fn fingerprints() -> String {
    sha256(FINGERPRINTS)
}

pub(super) fn sha256(bytes: &[u8]) -> String {
    hex(&Sha256::digest(bytes))
}

pub(super) fn hex(bytes: &[u8]) -> String {
    let mut hex = String::with_capacity(2 * bytes.len());
    for &byte in bytes {
        hex.push(char::from(DIGITS[usize::from(byte >> 4)]));
        hex.push(char::from(DIGITS[usize::from(byte & 0xf)]));
    }

    hex
}

/// Whether heka-check accepted on this machine the instance
/// a lock entry names; the entry in `heka.lock` is no proof.
pub(super) fn accepted(entry: &str) -> bool {
    cache().is_some_and(|cache| {
        cache
            .join(ACCEPTED)
            .join(sha256(entry.as_bytes()))
            .is_file()
    })
}

/// Records that heka-check accepted the instance `entry` names.
///
/// # Errors
/// The record cannot be written.
pub(super) fn record_accepted(entry: &str) -> Result<(), String> {
    let Some(records) = cache().map(|cache| cache.join(ACCEPTED)) else {
        return Ok(());
    };

    fs::create_dir_all(&records)
        .map_err(|error| format!("error: cannot make {}: {error}\n", records.display()))?;

    let record = records.join(sha256(entry.as_bytes()));

    fs::write(&record, b"").map_err(|error| {
        format!(
            "error: cannot record heka-check's acceptance at {}: {error}\n",
            record.display()
        )
    })
}

fn unpinned(
    feature: bool,
    pinned: bool,
    named: Option<PathBuf>,
) -> Result<Option<PathBuf>, String> {
    match named {
        None => Ok(None),
        Some(path) if !feature => Err(format!(
            "error: {UNPINNED} names heka-check at {}, and this hkc, built without \
             its `unpinned-checker` feature, runs only its pinned build\n{FEATURE}",
            path.display()
        )),
        Some(_) if pinned => Err(format!(
            "error: both {VARIABLE} and {UNPINNED} name heka-check, and hkc runs only one\n"
        )),
        Some(path) => Ok(Some(path)),
    }
}

fn cache() -> Option<PathBuf> {
    env::var_os("HOME").map(|home| PathBuf::from(home).join(".cache").join("hkc"))
}

fn created_cache() -> Result<PathBuf, String> {
    let Some(cache) = cache() else {
        return Err(String::from(
            "error: HOME is unset, and hkc keeps heka-check under it\n",
        ));
    };

    fs::create_dir_all(&cache)
        .map_err(|error| format!("error: cannot make {}: {error}\n", cache.display()))?;

    Ok(cache)
}

fn holds(path: &Path, pinned: &str) -> Result<bool, String> {
    match file_sha256(path) {
        Ok(actual) => Ok(actual == pinned),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(format!("error: cannot read {}: {error}\n", path.display())),
    }
}

/// Holds the file `HEKA_CHECK` names to the pin and keeps
/// its bytes at `path`, the one copy hkc runs, never the
/// named file, which may change between a hash and a run.
fn taken(
    source: &Path,
    pinned: &str,
    platform: &str,
    kept: bool,
    cache: &Path,
    path: &Path,
) -> Result<(), String> {
    let (copy, actual) = match kept {
        true => {
            let actual =
                file_sha256(source).map_err(|error| unreadable(source, VARIABLE, &error))?;

            (None, actual)
        }
        false => {
            let (copy, actual) = copied(source, VARIABLE, cache)?;

            (Some(copy), actual)
        }
    };

    if actual != pinned {
        return Err(format!(
            "error: {VARIABLE} names heka-check at {}, which hashes to {actual}, \
             and hkc pins {pinned} for {platform}\n{UNSET}",
            source.display()
        ));
    }

    match copy {
        Some(copy) => keep(copy, path),
        None => Ok(()),
    }
}

fn fetched(pinned: &str, platform: &str, cache: &Path, path: &Path) -> Result<(), String> {
    let partial = temporary(cache).map_err(|error| {
        format!(
            "error: cannot make a file in {}: {error}\n",
            cache.display()
        )
    })?;

    // formal/tools/publish.sh uploads each build under this key.
    let url = format!("{RELEASES}/{VERSION}/{platform}/heka-check-{pinned}");

    let output = Command::new("curl")
        .args(CURL)
        .arg("--output")
        .arg(partial.path())
        .arg(&url)
        .output()
        .map_err(|error| {
            format!("error: cannot run curl, which downloads heka-check: {error}\n{SOURCE}")
        })?;

    if !output.status.success() {
        return Err(format!(
            "error: curl cannot download heka-check from {url}: {}\n{SOURCE}",
            String::from_utf8_lossy(&output.stderr).trim_end()
        ));
    }

    let actual = file_sha256(partial.path())
        .map_err(|error| format!("error: cannot read {}: {error}\n", partial.path().display()))?;

    if actual != pinned {
        return Err(format!(
            "error: heka-check from {url} hashes to {actual}, and hkc pins {pinned}\n"
        ));
    }

    keep(partial, path)
}

fn copied(
    source: &Path,
    variable: &str,
    directory: &Path,
) -> Result<(NamedTempFile, String), String> {
    let mut file = fs::File::open(source).map_err(|error| unreadable(source, variable, &error))?;

    let mut copy = temporary(directory).map_err(|error| {
        format!(
            "error: cannot make a file in {}: {error}\n",
            directory.display()
        )
    })?;

    let actual = hashed(&mut file, &mut copy).map_err(|error| {
        format!(
            "error: cannot copy heka-check from {} into {}: {error}\n",
            source.display(),
            directory.display()
        )
    })?;

    Ok((copy, actual))
}

fn keep(copy: NamedTempFile, path: &Path) -> Result<(), String> {
    copy.persist(path).map(drop).map_err(|error| {
        format!(
            "error: cannot keep heka-check at {}: {error}\n",
            path.display()
        )
    })
}

fn unreadable(source: &Path, variable: &str, error: &io::Error) -> String {
    format!(
        "error: cannot read heka-check at {}, which {variable} names: {error}\n",
        source.display()
    )
}

#[cfg(unix)]
fn temporary(directory: &Path) -> io::Result<NamedTempFile> {
    tempfile::Builder::new()
        .permissions(std::os::unix::fs::PermissionsExt::from_mode(0o755))
        .tempfile_in(directory)
}

#[cfg(not(unix))]
fn temporary(directory: &Path) -> io::Result<NamedTempFile> {
    NamedTempFile::new_in(directory)
}

fn file_sha256(path: &Path) -> io::Result<String> {
    hashed(&mut fs::File::open(path)?, &mut io::sink())
}

fn hashed(from: &mut impl Read, to: &mut impl Write) -> io::Result<String> {
    let mut hasher = Sha256::new();
    let mut buffer = [0; 1 << 16];

    loop {
        match from.read(&mut buffer) {
            Ok(0) => break,
            Ok(read) => {
                hasher.update(&buffer[..read]);
                to.write_all(&buffer[..read])?;
            }
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            Err(error) => return Err(error),
        }
    }

    Ok(hex(&hasher.finalize()))
}

fn sha256_hex(digest: &str) -> bool {
    digest.len() == 64
        && digest
            .bytes()
            .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::unpinned;

    #[test]
    fn unpinned_unset_leaves_pin() {
        for (feature, pinned) in [(true, true), (true, false), (false, true), (false, false)] {
            assert_eq!(unpinned(feature, pinned, None), Ok(None));
        }
    }

    #[test]
    fn unpinned_refused_without_feature() {
        for pinned in [false, true] {
            let refused = unpinned(false, pinned, Some(PathBuf::from("local"))).unwrap_err();

            assert!(
                refused.contains("built without its `unpinned-checker` feature"),
                "{refused}"
            );
        }
    }

    #[test]
    fn unpinned_refused_beside_pinned_build() {
        let refused = unpinned(true, true, Some(PathBuf::from("local"))).unwrap_err();

        assert!(
            refused.contains("both HEKA_CHECK and HEKA_CHECK_UNPINNED name heka-check"),
            "{refused}"
        );
    }

    #[test]
    fn unpinned_taken_with_feature() {
        assert_eq!(
            unpinned(true, false, Some(PathBuf::from("local"))),
            Ok(Some(PathBuf::from("local")))
        );
    }
}
