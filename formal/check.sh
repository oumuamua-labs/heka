#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: MIT OR Apache-2.0

# Every check of the gate, in order. The version tie
# runs last, after every other check has reported.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"

python3 -I tools/escape_scan.py .
python3 -I tools/pins.py check pins.txt pins.toml statement heka
lake build Statement Heka heka-check stage-run heka-mutants
# Each executable declares `main`, and one environment loads one.
lake env bash tools/axioms.sh statement:Statement heka:Heka heka:Main
lake env bash tools/axioms.sh heka:StageRun
lake env bash tools/axioms.sh heka:HekaTests.Mutants
lake env bash tools/fingerprints.sh check fingerprints.txt Statement Heka.Sound -- Statement \
  Heka.bytesOf Heka.Sound.relational Heka.Sound.deterministic Heka.Sound.verdict_sound
lake env bash tools/export.sh Statement Heka > .lake/export.ndjson
bash tools/kernels.sh .lake/export.ndjson
rm .lake/export.ndjson
bash tools/controls.sh
suite=../hkc/tests/programs
artifacts=$(cargo metadata --format-version 1 --no-deps --offline \
  --manifest-path "$suite/Cargo.toml" | python3 -I -c 'import json, sys
metadata = json.load(sys.stdin)
print(metadata["target_directory"] + "/heka/" + metadata["packages"][0]["name"])')
instances=()
while IFS= read -r name; do
  instances+=("$artifacts/$name")
done < <(awk -F'"' '/^name = /{print $2}' "$suite/heka.lock")
if ((${#instances[@]} == 0)); then
  echo "error: $suite/heka.lock lists no instance" >&2
  exit 1
fi
for instance in "${instances[@]}"; do
  heka/.lake/build/bin/heka-check "$instance.stage" "$instance.preimage" \
    "$instance.certificate" >/dev/null
done
lake exe heka-mutants "${instances[@]}"
bash tools/reproducible.sh
python3 -I tools/versions.py
