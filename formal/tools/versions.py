# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: MIT OR Apache-2.0

"""Hold heka's Rust and Lean dependencies on hekate to one release.

python3 -I tools/versions.py, from formal/.

The theorems here hold of heka's circuits only when heka links the crates the required models
transcribe. Each model's Lake package carries the release of its crates as its version: hekate's
model the workspace's core crates, hekate-keccak's model the chiplet. heka's Cargo.lock must
resolve each crate a model transcribes to exactly that model's version, and hekate-math to the
version hekate's own tree resolves.

A version is only a label, and each crate must also come from where that release lives. That is
crates.io, a crate of the checkout the model sits in with no uncommitted change, which a local
patch points heka at, or the commit that checkout stands at, which a git patch pins heka to.
"""

import json
import pathlib
import subprocess
import sys
import tomllib

MODELS = {
    "hekate": [
        "hekate-core",
        "hekate-crypto",
        "hekate-gadgets",
        "hekate-program",
        "hekate-verifier",
    ],
    "hekate-keccak": ["hekate-keccak"],
}


REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"


class Refusal(Exception):
    pass


def run(*command: str) -> str:
    """What `command` prints, refused where it fails."""
    result = subprocess.run(command, capture_output=True, text=True)
    if result.returncode != 0:
        raise Refusal(f"{' '.join(command)} fails: {result.stderr.strip()}")
    return result.stdout


def resolved(heka: pathlib.Path) -> dict[str, list[dict]]:
    """Every package heka's workspace resolves, by name, as cargo reports it."""
    metadata = json.loads(run("cargo", "metadata", "--format-version", "1", "--locked",
                              "--offline", "--manifest-path", str(heka / "Cargo.toml")))
    packages: dict[str, list[dict]] = {}
    for package in metadata["packages"]:
        packages.setdefault(package["name"], []).append(package)
    return packages


def patched(package: dict, model: pathlib.Path) -> str | None:
    """Why heka's path `package` is not a crate of its model's checkout with no uncommitted
    change, or `None` where it is."""
    name = package["name"]
    crate = pathlib.Path(package["manifest_path"]).parent.resolve()
    repo = pathlib.Path(run("git", "-C", str(model), "rev-parse", "--show-toplevel").strip())
    if not crate.is_relative_to(repo):
        return f"heka links {name} from {crate}, outside {repo}, the checkout of its model"
    if run("git", "-C", str(repo), "status", "--porcelain", "--untracked-files=all", "--",
           str(crate)):
        return f"heka links {name} from {crate}, which has uncommitted changes"
    return None


def pinned(crate: str, source: str, model: pathlib.Path) -> str | None:
    """Why heka's `source` of `crate` is neither crates.io nor the commit
    its model's checkout stands at, or `None` where it is that commit."""
    origin, _, commit = source.rpartition("#")
    if not origin.startswith("git+"):
        return (f"heka links {crate} from {source}, neither crates.io nor a commit of its "
                f"model's checkout")

    head = run("git", "-C", str(model), "rev-parse", "HEAD").strip()
    if commit != head:
        return f"heka links {crate} from commit {commit}, its model's checkout stands at {head}"

    return None


def locked(lock: pathlib.Path, crate: str) -> tuple[str, str | None]:
    """The one version of `crate` that `lock` resolves, and the source it records, `None` for a
    path package."""
    packages = tomllib.loads(lock.read_text())["package"]
    entries = {(p["version"], p.get("source")) for p in packages if p["name"] == crate}
    if len(entries) != 1:
        versions = sorted({version for version, _ in entries})
        raise Refusal(f"{lock} resolves {crate} to {versions or 'nothing'}, not one version")
    return next(iter(entries))


def model_package(formal: pathlib.Path, name: str) -> pathlib.Path:
    """The directory of Lake package `name` the workspace's manifest records, under the «» quotes
    Lake puts on a name that is no Lean identifier."""
    manifest = json.loads((formal / "lake-manifest.json").read_text())
    entries = [p for p in manifest["packages"] if p["name"].strip("«»") == name]
    if len(entries) != 1:
        raise Refusal(f"lake-manifest.json records no {name} package, or more than one")
    entry = entries[0]
    match entry["type"]:
        case "path":
            return (formal / entry["dir"]).resolve()
        case "git":
            return (formal / manifest["packagesDir"] / name / (entry.get("subDir") or "")).resolve()
        case other:
            raise Refusal(f"lake-manifest.json records {name} as a {other} package")


def release(package: pathlib.Path) -> str:
    """The version the model package's lakefile names."""
    version = tomllib.loads((package / "lakefile.toml").read_text()).get("version")
    if not version:
        raise Refusal(f"{package / 'lakefile.toml'} names no version")
    return version


def main() -> int:
    formal = pathlib.Path(__file__).resolve().parent.parent
    heka_lock = formal.parent / "Cargo.lock"
    try:
        failures = []
        releases = {name: release(model_package(formal, name)) for name in MODELS}
        paths: dict[str, list[dict]] | None = None
        for name, crates in MODELS.items():
            model = model_package(formal, name)
            for crate in crates:
                linked, source = locked(heka_lock, crate)
                if linked != releases[name]:
                    failures.append(
                        f"heka links {crate} {linked}, the {name} model transcribes "
                        f"{releases[name]}"
                    )
                if source is None:
                    paths = paths if paths is not None else resolved(formal.parent)
                    failures += [why for package in paths.get(crate, [])
                                 if (why := patched(package, model)) is not None]
                elif source != REGISTRY and (why := pinned(crate, source, model)) is not None:
                    failures.append(why)
        hekate_lock = model_package(formal, "hekate").parent / "Cargo.lock"
        linked_math, _ = locked(heka_lock, "hekate-math")
        model_math, _ = locked(hekate_lock, "hekate-math")
        if linked_math != model_math:
            failures.append(
                f"heka links hekate-math {linked_math}, the model's hekate resolves {model_math}"
            )
    except (OSError, KeyError, tomllib.TOMLDecodeError, json.JSONDecodeError, Refusal) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    for failure in failures:
        print(f"error: {failure}", file=sys.stderr)
    if failures:
        print(f"versions: {len(failures)} mismatches with the models", file=sys.stderr)
        return 1
    models = ", ".join(f"{name} {version}" for name, version in releases.items())
    print(f"versions: heka links {models} and hekate-math {linked_math}, as the models")
    return 0


if __name__ == "__main__":
    sys.exit(main())
