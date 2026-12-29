# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: MIT OR Apache-2.0

"""Refuse every Lean escape under formal/, outside comments and literals.

python3 -I tools/escape_scan.py DIR...

Refused: sorry, admit, a declared axiom, native_decide, decide +native, bv_decide, ofReduceBool,
trustCompiler, implemented_by, extern, unsafe, skipKernelTC, genCtorIdx, code run at build time
(#eval, run_cmd, run_elab, run_meta, initialize), a lakefile option set in a file, maxRecDepth,
and maxHeartbeats outside `set_option ... in`.

Files are tokenized as Lean 4.36 does, and read twice: strings plain, then string braces as code,
since only the syntax around a string makes it interpolated.

A lakefile uses only the workspace's keys, and a package that builds sets exactly LEAN_OPTIONS.
"""

import os
import pathlib
import re
import sys
import tomllib

WORDS = [
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "bv_decide",
    "implemented_by",
    "extern",
    "unsafe",
    "ofReduceBool",
    "trustCompiler",
    "skipKernelTC",
    "run_cmd",
    "run_elab",
    "run_meta",
    "initialize",
    "builtin_initialize",
]

PATTERNS = [re.compile(rf"\b{word}\b") for word in WORDS] + [
    re.compile(r"#eval\b"),
    re.compile(r"\+\s*native\b"),
    re.compile(r"\bnative\s*:=\s*true\b"),
    re.compile(
        r"set_option\s+«?(autoImplicit|relaxedAutoImplicit|warningAsError|maxRecDepth|genCtorIdx)\b"
    ),
    re.compile(r"set_option\s+«?linter\b[\w.«»]*"),
    re.compile(r"set_option\s+«?maxHeartbeats»?\s+\d+\b(?!\s+in\b)"),
]

LAKEFILE_KEYS = {
    "": {"name", "version", "defaultTargets", "leanOptions", "require", "lean_lib", "lean_exe"},
    "require": {"name", "path", "git", "rev", "subDir", "scope"},
    "lean_lib": {"name", "globs", "roots"},
    "lean_exe": {"name", "root"},
}

LEAN_OPTIONS = {"autoImplicit": False, "relaxedAutoImplicit": False, "warningAsError": True}

CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'])'", re.DOTALL)
RAW = re.compile(r'r(#*)"')
RAW_TAIL = re.compile(r'#*"')

DECIMAL = "0123456789"
RADIX = {"b": "01", "o": "01234567", "x": "0123456789abcdefABCDEF"}


class Unterminated(ValueError):
    """A comment, literal or interpolation the file never closes."""


def letter_like(char: str) -> bool:
    """Lean 4.36's `isLetterLike`."""
    code = ord(char)
    return (
        (0x3B1 <= code <= 0x3C9 and code != 0x3BB)
        or (0x391 <= code <= 0x3A9 and code not in (0x3A0, 0x3A3))
        or 0x3CA <= code <= 0x3FB
        or 0x1F00 <= code <= 0x1FFE
        or 0x2100 <= code <= 0x214F
        or 0x1D49C <= code <= 0x1D59F
        or (0xC0 <= code <= 0xFF and code not in (0xD7, 0xF7))
        or 0x100 <= code <= 0x17F
    )


def subscript(char: str) -> bool:
    """Lean 4.36's `isSubScriptAlnum`."""
    code = ord(char)
    return (
        0x2080 <= code <= 0x2089
        or 0x2090 <= code <= 0x209C
        or 0x1D62 <= code <= 0x1D6A
        or code == 0x2C7C
    )


def id_first(char: str) -> bool:
    return (char.isascii() and char.isalpha()) or char == "_" or letter_like(char)


def id_rest(char: str) -> bool:
    return (
        (char.isascii() and char.isalnum())
        or char in "_'!?"
        or letter_like(char)
        or subscript(char)
    )


def strip(source: str, interpolated: bool) -> str:
    """Blank comments and literals, keeping line breaks, names and,
    with `interpolated`, the code inside string braces."""
    out: list[str] = []
    n = len(source)

    def line(i: int) -> int:
        return source.count("\n", 0, i) + 1

    def keep(start: int, end: int) -> None:
        out.append(source[start:end])

    def blank(start: int, end: int) -> None:
        out.extend("\n" if c == "\n" else " " for c in source[start:end])

    def comment(i: int) -> int:
        depth = 0
        j = i
        while j < n:
            if source.startswith("/-", j):
                depth += 1
                j += 2
            elif source.startswith("-/", j):
                depth -= 1
                j += 2
                if depth == 0:
                    blank(i, j)
                    return j
            else:
                j += 1
        raise Unterminated(f"block comment of line {line(i)} never closes")

    def literal(i: int, braces: bool) -> int:
        start = i
        j = i + 1
        while j < n:
            if source[j] == "\\":
                j += 2
            elif source[j] == '"':
                blank(start, j + 1)
                return j + 1
            elif source[j] == "{" and braces:
                blank(start, j + 1)
                j = code(j + 1, closing=True)
                start = j - 1
            else:
                j += 1
        raise Unterminated(f"string of line {line(i)} never closes")

    def string(i: int) -> int:
        if interpolated:
            mark = len(out)
            try:
                return literal(i, braces=True)
            except Unterminated:
                del out[mark:]
        return literal(i, braces=False)

    def digits(i: int, allowed: str, needed: bool) -> int:
        while i < n and (source[i] == "_" or source[i] in allowed):
            needed = source[i] == "_"
            i += 1
        if needed:
            raise ValueError(f"numeral of line {line(i)} ends without its digits")
        return i

    def numeral(i: int) -> int:
        start = i
        if source[i] == "0" and source[i + 1:i + 2].lower() in RADIX:
            i = digits(i + 2, RADIX[source[i + 1].lower()], needed=True)
        else:
            i = digits(i, DECIMAL, needed=False)
            if source.startswith(".", i) and source[i + 1:i + 2] in tuple(DECIMAL):
                i = digits(i + 1, DECIMAL, needed=False)
            if source[i:i + 1] in ("e", "E"):
                j = i + 2 if source[i + 1:i + 2] in ("+", "-") else i + 1
                i = digits(j, DECIMAL, needed=True)
        keep(start, i)
        return i

    def name(i: int) -> int:
        start = i
        while True:
            if source[i] == "«":
                end = source.find("»", i)
                if end < 0:
                    raise Unterminated(f"«» identifier of line {line(i)} never closes")
                i = end + 1
            else:
                i += 1
                while i < n and id_rest(source[i]):
                    i += 1
            if i + 1 < n and source[i] == "." and (id_first(source[i + 1]) or source[i + 1] == "«"):
                i += 1
                continue
            break
        if source[i - 1] == "r" and RAW_TAIL.match(source, i):
            raise ValueError(
                f"line {line(i)}: a name ending in r runs into a string, which Lean may read as a "
                "raw string: put a space before the string"
            )
        if source[i - 1] == "'" and source.startswith('"', i):
            raise ValueError(
                f"line {line(i)}: a name ending in a prime runs into a string, which Lean may "
                "read as a character: put a space before the string"
            )
        keep(start, i)
        return i

    def code(i: int, closing: bool) -> int:
        depth = 0
        while i < n:
            c = source[i]
            raw = RAW.match(source, i) if c == "r" else None
            char = CHAR.match(source, i) if c == "'" else None
            if source.startswith("/-", i):
                i = comment(i)
            elif source.startswith("--", i):
                end = source.find("\n", i)
                end = n if end < 0 else end
                blank(i, end)
                i = end
            elif c == '"':
                i = string(i)
            elif source.startswith("''", i):
                keep(i, i + 2)
                i += 2
            elif char:
                blank(i, char.end())
                i = char.end()
            elif "0" <= c <= "9":
                i = numeral(i)
            elif c == "`" and i + 1 < n and (id_first(source[i + 1]) or source[i + 1] == "«"):
                keep(i, i + 1)
                i = name(i + 1)
            elif raw:
                end = source.find('"' + raw.group(1), raw.end())
                if end < 0:
                    raise Unterminated(f"raw string of line {line(i)} never closes")
                blank(i, end + 1 + len(raw.group(1)))
                i = end + 1 + len(raw.group(1))
            elif id_first(c) or c == "«":
                i = name(i)
            elif c == "}" and depth == 0 and closing:
                return i + 1
            else:
                depth += {"{": 1, "}": -1}.get(c, 0)
                keep(i, i + 1)
                i += 1
        if closing:
            raise Unterminated("an interpolation never closes")
        return i

    code(0, closing=False)
    return "".join(out)


def lakefile(path: pathlib.Path) -> list[str]:
    """The keys and options of a lakefile past what the workspace allows."""
    config = tomllib.loads(path.read_text(encoding="utf-8"))
    hits = [f"{path}: key {key}" for key in config if key not in LAKEFILE_KEYS[""]]
    for table in ("require", "lean_lib", "lean_exe"):
        for entry in config.get(table, []):
            hits += [f"{path}: {table} key {key}" for key in entry
                     if key not in LAKEFILE_KEYS[table]]
    options = config.get("leanOptions", {})
    for key, value in options.items():
        if key not in LEAN_OPTIONS or LEAN_OPTIONS[key] != value:
            hits.append(f"{path}: leanOptions {key} = {value}")
    if "lean_lib" in config or "lean_exe" in config:
        hits += [f"{path}: leanOptions lacks {key} = {str(value).lower()}"
                 for key, value in LEAN_OPTIONS.items() if key not in options]
    return hits


def sources(root: pathlib.Path) -> list[pathlib.Path]:
    """Every file under `root` but those of a .lake folder, where other jobs write meanwhile."""
    def unread(error: OSError) -> None:
        raise error

    found = []
    for directory, inner, files in os.walk(root, onerror=unread):
        inner[:] = [name for name in inner if name != ".lake"]
        found += [pathlib.Path(directory, name) for name in files]
    return sorted(found)


def scan(root: pathlib.Path) -> list[str]:
    hits = []
    files = sources(root)
    for path in files:
        if path.name == "lakefile.toml":
            hits += lakefile(path)
        elif path.name.startswith("lakefile."):
            hits.append(f"{path}: a lakefile other than lakefile.toml, which runs code of its own")
    scanned = 0
    for path in files:
        if not path.name.endswith(".lean"):
            continue
        scanned += 1
        source = path.read_text(encoding="utf-8")
        found: set[tuple[int, str]] = set()
        errors: set[str] = set()
        for interpolated in (False, True):
            try:
                code = strip(source, interpolated)
            except ValueError as error:
                errors.add(str(error))
                continue
            for pattern in PATTERNS:
                for match in pattern.finditer(code):
                    number = code.count("\n", 0, match.start()) + 1
                    found.add((number, " ".join(match.group(0).split())))
        hits += [f"{path}: {error}" for error in sorted(errors)]
        hits += [f"{path}:{number}: {text}" for number, text in sorted(found)]
    if scanned == 0:
        hits.append(f"{root}: holds no .lean file to scan")
    return hits


def main(argv: list[str]) -> int:
    if not argv:
        print("usage: escape_scan.py DIR...", file=sys.stderr)
        return 2
    hits = []
    for arg in argv:
        root = pathlib.Path(arg)
        if not root.is_dir():
            print(f"error: {arg} is not a directory", file=sys.stderr)
            return 2
        hits += scan(root)
    for hit in hits:
        print(f"escape: {hit}", file=sys.stderr)
    if hits:
        return 1
    print("escape scan: clean")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
