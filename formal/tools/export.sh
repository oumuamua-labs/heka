#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: MIT OR Apache-2.0

# Export.lean is compiled first: Lean's interpreter takes five times as long over the library.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
project_path=${LEAN_PATH:-}
unset LEAN_PATH

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lean --root="$here" -c "$work/Export.c" "$here/Export.lean" >&2
leanc -O3 -o "$work/export" "$work/Export.c" "$(lean --print-prefix)/lib/lean/libLeanExport.a"
"$work/export" "$project_path" "$@"
