#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: MIT OR Apache-2.0

# Two clean builds of heka-check must be equal byte for byte, and hkc/checker.txt must pin their
# hash for this platform beside the hashes of the statement fingerprints and of the hekate model
# they were built from: hkc runs no other checker, and a clean checkout with that model builds this
# one. The model is hashed as hekate's git tree holds it, and a model with uncommitted changes is
# refused. Each build starts with no output of this workspace's packages; Mathlib and the model
# arrive built at their pinned versions.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

repo=
model_paths=()
while IFS= read -r model; do
  top=$(git -C "$model" rev-parse --show-toplevel)
  if [[ -n $repo && $top != "$repo" ]]; then
    echo "error: hekate's models sit in $repo and $top, where one checkout is pinned" >&2
    exit 1
  fi
  repo=$top
  prefix=$(git -C "$model" rev-parse --show-prefix)
  model_paths+=("${prefix%/}")
done < <(python3 -I -c '
import json
manifest = json.load(open("lake-manifest.json"))
for name in ("hekate", "hekate-keccak"):
    entries = [p for p in manifest["packages"] if p["name"].strip("«»") == name]
    entry = entries[0] if len(entries) == 1 else {}
    if entry.get("type") == "path":
        print(entry["dir"])
    elif entry.get("type") == "git":
        print("/".join(filter(None, [manifest["packagesDir"], name, entry.get("subDir")])))
')

if ((${#model_paths[@]} != 2)); then
  echo "error: lake-manifest.json records hekate's two models other than once each" >&2
  exit 1
fi

if [[ -n $(git -C "$repo" status --porcelain --untracked-files=all -- "${model_paths[@]}") ]]; then
  echo "error: hekate's model in $repo has uncommitted changes, which no pin comes from" >&2
  exit 1
fi

hekate=$(git -C "$repo" ls-tree -r HEAD -- "${model_paths[@]}" | shasum -a 256 | cut -d' ' -f1)

case "$(uname -s)-$(uname -m)" in
  Darwin-arm64) platform=aarch64-macos ;;
  Darwin-x86_64) platform=x86_64-macos ;;
  Linux-aarch64) platform=aarch64-linux ;;
  Linux-x86_64) platform=x86_64-linux ;;
  *)
    echo "error: hkc names no platform for $(uname -sm)" >&2
    exit 1
    ;;
esac

built() {
  rm -rf heka/.lake/build statement/.lake/build
  lake build heka-check >&2
}

built
first=$(shasum -a 256 heka/.lake/build/bin/heka-check | cut -d' ' -f1)
built
second=$(shasum -a 256 heka/.lake/build/bin/heka-check | cut -d' ' -f1)

if [[ "$first" != "$second" ]]; then
  echo "error: two clean builds of heka-check differ: $first and $second" >&2
  exit 1
fi

statement=$(shasum -a 256 fingerprints.txt | cut -d' ' -f1)
unpinned=0

for pin in "$statement statement" "$hekate hekate" "$first $platform"; do
  if ! grep -qxF -- "$pin" ../hkc/checker.txt; then
    echo "error: hkc/checker.txt lacks the line: $pin" >&2
    unpinned=1
  fi
done

if ((unpinned)); then
  exit 1
fi

echo "reproducible: heka-check $first, pinned for $platform"
