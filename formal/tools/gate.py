# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: MIT OR Apache-2.0

"""Run the jobs of the formal gate, the independent ones at once, each with its time and memory.

python3 -I tools/gate.py [JOB...], from formal/, as check.sh runs it.

With no name every job runs. With names those run and every job they read, and
the last line counts the jobs that did not. A failed job stops the jobs that read
it, the others still report, and the gate fails. Only `build` writes into the
workspace: every other job reads it, or works in a folder of its own under .lake.
"""

import contextlib
import dataclasses
import json
import os
import pathlib
import signal
import subprocess
import sys
import tempfile
import time
import tomllib
import typing

SUITE = pathlib.Path("../hkc/tests/programs")

# What a job is counted at. As many run at once as the machine's memory holds.
JOB_BYTES = 5 << 30


@dataclasses.dataclass(frozen=True)
class Job:
    """A bash script, given the suite's instances where `suite` is set."""

    script: str
    reads: str | None = None
    suite: bool = False


# Those that can start do it in this order, the longest first.
JOBS = {
    "scan": Job("python3 -I tools/escape_scan.py ."),
    # A Lean file can run code while it is built, and the scan refuses one that does.
    "build": Job("lake build Statement Heka heka-check stage-run heka-mutants", reads="scan"),
    "kernels": Job(
        """
        export=$(mktemp .lake/export.XXXXXX)
        trap 'rm -f "$export"' EXIT
        lake env bash tools/export.sh Statement Heka > "$export"
        bash tools/kernels.sh "$export"
        """,
        reads="build",
    ),
    "reproducible": Job("bash tools/reproducible.sh", reads="build"),
    "controls": Job("bash tools/controls.sh", reads="build"),
    "mutants": Job('heka/.lake/build/bin/heka-mutants "$@"', reads="build", suite=True),
    "axioms": Job(
        """
        # Each executable declares `main`, and one environment loads one.
        lake env bash tools/axioms.sh statement:Statement heka:Heka heka:Main
        lake env bash tools/axioms.sh heka:StageRun
        lake env bash tools/axioms.sh heka:HekaTests.Mutants
        """,
        reads="build",
    ),
    "fingerprints": Job(
        """
        lake env python3 -I tools/fingerprints.py check fingerprints.txt Statement Heka.Sound -- \\
          Statement Heka.bytesOf Heka.Sound.relational Heka.Sound.deterministic \\
          Heka.Sound.verdict_sound
        """,
        reads="build",
    ),
    "instances": Job(
        """
        for instance in "$@"; do
          heka/.lake/build/bin/heka-check "$instance.stage" "$instance.preimage" \\
            "$instance.certificate" > /dev/null
        done
        echo "instances: heka-check accepts all $#"
        """,
        reads="build",
        suite=True,
    ),
    "pins": Job("python3 -I tools/pins.py check pins.txt pins.toml statement heka"),
    "versions": Job("python3 -I tools/versions.py"),
}


@dataclasses.dataclass(frozen=True)
class Outcome:
    result: str
    seconds: float = 0
    largest: int = 0


@dataclasses.dataclass(frozen=True)
class Running:
    name: str
    process: subprocess.Popen
    log: typing.BinaryIO
    start: float


def instances() -> list[str]:
    """Each suite instance's files as `hkc build` wrote them, by their path without a suffix."""
    metadata = json.loads(subprocess.run(
        ["cargo", "metadata", "--format-version", "1", "--no-deps", "--offline",
         "--manifest-path", str(SUITE / "Cargo.toml")],
        check=True, stdout=subprocess.PIPE).stdout)
    built = pathlib.Path(metadata["target_directory"], "heka", metadata["packages"][0]["name"])
    lock = tomllib.loads((SUITE / "heka.lock").read_text(encoding="utf-8"))
    return [str(built / entry["name"]) for entry in lock.get("instance", [])]


def with_reads(names: typing.Iterable[str]) -> list[str]:
    """The jobs named and every job they read, in the table's order."""
    chosen: set[str] = set()
    for name in names:
        while name is not None and name not in chosen:
            chosen.add(name)
            name = JOBS[name].reads
    return [name for name in JOBS if name in chosen]


def started(name: str, suite: list[str]) -> Running:
    log = tempfile.TemporaryFile()
    command = ["bash", "-euo", "pipefail", "-c", JOBS[name].script, name]
    # A Lean program that panics otherwise goes on with a default value.
    env = {**os.environ, "LEAN_ABORT_ON_PANIC": "1"}
    start = time.monotonic()
    process = subprocess.Popen(
        command + (suite if JOBS[name].suite else []), env=env,
        stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
    print(f"gate: {name} started", flush=True)
    return Running(name, process, log, start)


def reported(job: Running, result: str) -> float:
    """Prints the job's result and all it wrote, and gives the seconds it took."""
    seconds = time.monotonic() - job.start
    print(f"gate: {job.name} {result}, {seconds:.0f} s", flush=True)
    with job.log as log:
        log.seek(0)
        sys.stdout.buffer.write(log.read())
        sys.stdout.buffer.flush()
    return seconds


def ended(running: dict[int, Running]) -> tuple[str, Outcome]:
    """Waits for the next job to end, reports it, and gives its outcome."""
    pid, status, usage = os.wait4(-1, 0)
    job = running.pop(pid)
    job.process.returncode = os.waitstatus_to_exitcode(status)
    result = "passed" if job.process.returncode == 0 else "failed"
    largest = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    return job.name, Outcome(result, reported(job, result), largest)


def run(names: list[str], suite: list[str], limit: int) -> dict[str, Outcome]:
    """The outcome of each job, at most `limit` of them running at once."""
    waiting = list(names)
    running: dict[int, Running] = {}
    outcomes: dict[str, Outcome] = {}
    try:
        while waiting or running:
            for name in list(waiting):
                reads = JOBS[name].reads
                if reads in outcomes and outcomes[reads].result != "passed":
                    outcomes[name] = Outcome("not run")
                    waiting.remove(name)
                elif (reads is None or reads in outcomes) and len(running) < limit:
                    job = started(name, suite)
                    running[job.process.pid] = job
                    waiting.remove(name)
            if running:
                name, outcome = ended(running)
                outcomes[name] = outcome
    finally:
        for pid in running:
            # macOS refuses the signal to a job that has just ended.
            with contextlib.suppress(OSError):
                os.killpg(pid, signal.SIGTERM)
        for job in running.values():
            job.process.wait()
            reported(job, "stopped")
    return outcomes


def main(argv: list[str]) -> int:
    unknown = [name for name in argv if name not in JOBS]
    if unknown:
        print(f"error: no job {', '.join(unknown)}, the jobs are {' '.join(JOBS)}",
              file=sys.stderr)
        return 2
    names = with_reads(argv or JOBS)
    suite: list[str] = []
    if any(JOBS[name].suite for name in names):
        try:
            suite = instances()
        except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
            print(f"error: cannot list the instances of {SUITE}: {error}", file=sys.stderr)
            return 1
        if not suite:
            print(f"error: {SUITE / 'heka.lock'} lists no instance", file=sys.stderr)
            return 1
    for stop in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(stop, lambda number, _: sys.exit(128 + number))
    memory = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")
    limit = max(1, memory // JOB_BYTES)
    start = time.monotonic()
    print(f"gate: {len(names)} of {len(JOBS)} jobs, at most {limit} at once", flush=True)
    outcomes = run(names, suite, limit)
    print(f"\n{'job':13} {'result':8} {'time':>6} {'largest process':>16}")
    for name in names:
        outcome = outcomes[name]
        print(f"{name:13} {outcome.result:8} {outcome.seconds:4.0f} s "
              f"{outcome.largest / 1e9:13.1f} GB")
    failed = [name for name in names if outcomes[name].result != "passed"]
    left = len(JOBS) - len(names)
    print(f"gate: {len(names) - len(failed)} of {len(names)} jobs passed in "
          f"{time.monotonic() - start:.0f} s"
          + (f", the other {left} did not run" if left else ""))
    if failed:
        print(f"error: the gate fails on {', '.join(failed)}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
