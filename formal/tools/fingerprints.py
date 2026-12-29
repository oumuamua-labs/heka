# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: MIT OR Apache-2.0

"""Freeze the declarations the theorems trust by the SHA-256 of their terms.

lake env python3 -I tools/fingerprints.py (check|record) RECORD ROOT... -- NAME...

`Fingerprints.lean` says what is frozen and writes every term, one subterm a line.
Each line is hashed with the hashes of the lines it names in place of their numbers, and
a declaration that changes under its recorded fingerprint takes a collision of SHA-256.
"""

import hashlib
import io
import os
import pathlib
import re
import subprocess
import sys

WALK = pathlib.Path(__file__).resolve().parent / "Fingerprints.lean"
REFERENCE = re.compile(r"@(\d+)")
NAMED = re.compile(r"= @(\d+) (.+)\n")
RECORDED = re.compile(r"([0-9a-f]{64}) (.+)\n")


class Refusal(Exception):
    pass


def reached(arguments: list[str]) -> dict[str, str]:
    """The fingerprint of each declaration the walk writes, by name."""
    env = dict(os.environ)
    project = env.pop("LEAN_PATH", "")
    command = ["lean", "-DwarningAsError=true", "--run", str(WALK), project, *arguments]
    hashes: list[str] = []
    prints: dict[str, str] = {}
    with subprocess.Popen(command, env=env, stdout=subprocess.PIPE) as walk:
        for line in io.TextIOWrapper(walk.stdout, encoding="utf-8", newline="\n"):
            named = NAMED.fullmatch(line)
            if named is None:
                term = REFERENCE.sub(lambda part: hashes[int(part[1])], line)
                hashes.append(hashlib.sha256(term.encode()).hexdigest())
            elif named[2] in prints:
                raise Refusal(f"two declarations print as {named[2]}")
            else:
                prints[named[2]] = hashes[int(named[1])]
    if walk.returncode != 0:
        raise Refusal(f"the walk over the declarations exited with status {walk.returncode}")
    if not prints:
        raise Refusal(f"{' '.join(arguments)} reach no declaration")
    return prints


def recorded(record: pathlib.Path) -> dict[str, str]:
    """The fingerprint of each declaration `record` holds, by name."""
    if not record.is_file():
        raise Refusal(f"no record at {record}")
    prints: dict[str, str] = {}
    with record.open(encoding="utf-8", newline="\n") as lines:
        for number, line in enumerate(lines, 1):
            entry = RECORDED.fullmatch(line)
            if entry is None:
                raise Refusal(f"{record}:{number} is not '<sha256> <name>'")
            if entry[2] in prints:
                raise Refusal(f"{record}:{number} records {entry[2]} a second time")
            prints[entry[2]] = entry[1]
    return prints


def main(argv: list[str]) -> int:
    if len(argv) < 5 or argv[0] not in ("check", "record") or "--" not in argv[3:-1]:
        print("usage: fingerprints.py (check|record) RECORD ROOT... -- NAME...", file=sys.stderr)
        return 2
    mode, record, arguments = argv[0], pathlib.Path(argv[1]), argv[2:]
    names = ", ".join(arguments[arguments.index("--") + 1:])
    try:
        now = reached(arguments)
        before = now if mode == "record" else recorded(record)
    except (OSError, Refusal) as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    if mode == "record":
        with record.open("w", encoding="utf-8", newline="\n") as lines:
            lines.writelines(f"{now[name]} {name}\n" for name in sorted(now))
        print(f"fingerprints: recorded {len(now)} declarations reached from {names}")
        return 0
    differ = [f"changed: {name}" for name in sorted(now.keys() & before.keys())
              if now[name] != before[name]]
    differ += [f"unrecorded: {name}" for name in sorted(now.keys() - before.keys())]
    differ += [f"missing: {name}" for name in sorted(before.keys() - now.keys())]
    for line in differ:
        print(f"error: {line}", file=sys.stderr)
    if differ:
        print(f"fingerprints: {len(differ)} declarations differ from {record}", file=sys.stderr)
        return 1
    print(f"fingerprints: {len(now)} declarations reached from {names} match {record}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
