#!/usr/bin/env bash

# SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
# SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
# SPDX-License-Identifier: MIT OR Apache-2.0

# Negative controls: each check must refuse the escape planted for it, with its own diagnostic.
# They are planted in a small workspace of their own, whose root module holds one theorem, and
# nothing they plant ever stands in heka's sources. The last three run the build's executables.
set -euo pipefail
formal=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
tools=$formal/tools
bin=$formal/heka/.lake/build/bin

mkdir -p "$formal/.lake"
work=$(mktemp -d "$formal/.lake/controls.XXXXXX")
trap 'rm -rf "$work"' EXIT
cd "$work"

control=heka/Heka/Control.lean
dep=heka/Heka/ControlDep.lean
record=fingerprints.txt
export_file=$work/export.ndjson
tie=$work/versions
pinned=pins
pin_record=pins.txt
lakefile_dir=lakefile
broken=broken.certificate

mkdir -p heka/Heka
cp "$formal/lean-toolchain" lean-toolchain
printf 'name = "controls"\n\n[[require]]\nname = "heka"\npath = "heka"\n' > lakefile.toml
cat > heka/lakefile.toml <<'EOF'
name = "heka"

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
warningAsError = true

[[lean_lib]]
name = "Heka"
globs = ["Heka.*"]
EOF
printf 'module\n\n@[expose] public section\n\ntheorem plantedRoot : 1 = 1 := rfl\n' > heka/Heka.lean
ln -s "$tools" tools

plant() {
  printf 'module\n\n@[expose] public section\n\n%s\n' "$1" > "$control"
}

refused() {
  local what=$1 expected=$2
  shift 2
  local output
  if output=$("$@" 2>&1); then
    echo "control failed: $what was accepted" >&2
    exit 1
  fi
  if ! grep -qF -- "$expected" <<<"$output"; then
    echo "control failed: $what was refused without '$expected':" >&2
    echo "$output" >&2
    exit 1
  fi
  echo "control: $what refused"
}

accepted() {
  local what=$1
  shift
  local output
  if ! output=$("$@" 2>&1); then
    echo "control failed: $what was refused before the check under test ran:" >&2
    echo "$output" >&2
    exit 1
  fi
}

scan=(python3 -I "$tools/escape_scan.py" heka)
build=(lake build Heka.Control)
gate=(lake env bash "$tools/axioms.sh" heka:Heka.Control)
kernels=(bash "$tools/kernels.sh" "$export_file")

export_control() {
  lake env bash "$tools/export.sh" Heka.Control > "$export_file"
}

accepted "build of the root alone" lake build Heka
accepted "axiom gate on the root alone" lake env bash "$tools/axioms.sh" heka:Heka
accepted "gate over the root alone" python3 -I tools/gate.py scan

# The scan fails here, and the build and the axiom job, which read it, never run.
plant $'axiom plantedAxiom : False\n\ntheorem usesPlantedAxiom : False := plantedAxiom'
refused "gate over a declared axiom" "error: the gate fails on scan, build, axioms" \
  python3 -I tools/gate.py axioms
refused "escape scan of a declared axiom" "Control.lean:5: axiom" "${scan[@]}"
accepted "build of a declared axiom" "${build[@]}"
refused "axiom gate on a declared axiom" "depends on [plantedAxiom]" "${gate[@]}"
accepted "export of a declared axiom" export_control
refused "nanoda on a declared axiom" "export file declares unpermitted axiom" "${kernels[@]}"

# Code the compiler runs in place of what the kernel checks, refused by the axiom gate whatever the
# escape scan sees.
escape_refused() {
  local kind=$1
  plant "$2"
  accepted "build of $kind code" "${build[@]}"
  refused "axiom gate on $kind code" "compiles to code the kernel does not check ($kind)" \
    "${gate[@]}"
}

fast=$'def plantedFast (n : Nat) : Nat := n + 1\n\n'
slow='@[implemented_by plantedFast] def plantedSlow (n : Nat) : Nat := n'
escape_refused implemented_by "$fast$slow"
escape_refused extern '@[extern "planted"] opaque plantedExtern : Nat → Nat'
escape_refused unsafe 'unsafe def plantedUnsafe : Nat := 0'
forged=$'set_option genCtorIdx false in\ninductive Planted | a | b\n\n'
forged+=$'unsafe def Planted.ctorIdx._impl (x : Planted) : Nat := getObjTagNat x\n\n'
forged+=$'@[implemented_by Planted.ctorIdx._impl]\n'
forged+='def Planted.ctorIdx (x : Planted) : Nat := Planted.casesOn (motive := fun _ => Nat) x 1 0'
escape_refused implemented_by "$forged"
wrap=$'set_option genCtorIdx false in\ninductive PlantedWrap | mk (n : Nat)\n\n'
wrap+=$'unsafe def PlantedWrap.ctorIdx._impl (x : PlantedWrap) : Nat := getObjTagNat x\n\n'
wrap+=$'@[implemented_by PlantedWrap.ctorIdx._impl]\n'
wrap+=$'def PlantedWrap.ctorIdx (x : PlantedWrap) : Nat :=\n'
wrap+='  PlantedWrap.casesOn (motive := fun _ => Nat) x (fun _ => 0)'
escape_refused implemented_by "$wrap"

plant 'theorem plantedEscape : 2 + 2 = 4 := by native_decide'
refused "escape scan of native_decide" "Control.lean:5: native_decide" "${scan[@]}"
accepted "build of native_decide" "${build[@]}"
refused "axiom gate on native_decide" "error: 'plantedEscape' depends on [" "${gate[@]}"

plant 'theorem plantedEscape : 2 + 2 = 4 := by decide +native'
refused "escape scan of decide +native" "Control.lean:5: +native" "${scan[@]}"
accepted "build of decide +native" "${build[@]}"
refused "axiom gate on decide +native" "error: 'plantedEscape' depends on [" "${gate[@]}"

plant 'theorem plantedEscape : 1 = 2 := sorry'
refused "escape scan of sorry" "Control.lean:5: sorry" "${scan[@]}"
refused "build of sorry" "declaration uses" "${build[@]}"

plant $'def quote : Char := \'"\'\n\ntheorem plantedEscape : 1 = 2 := sorry'
refused "escape scan of sorry after a quote char" "Control.lean:7: sorry" "${scan[@]}"

plant $'set_option maxHeartbeats 0\n\ntheorem plantedEscape : 1 = 1 := rfl'
refused "escape scan of a file-wide heartbeat budget" \
  "Control.lean:5: set_option maxHeartbeats 0" "${scan[@]}"

plant $'set_option\n  maxHeartbeats 0\n\ntheorem plantedEscape : 1 = 1 := rfl'
refused "escape scan of a heartbeat budget across lines" \
  "Control.lean:5: set_option maxHeartbeats 0" "${scan[@]}"

plant $'set_option «debug».skipKernelTC true\n\ntheorem plantedEscape : 1 = 1 := rfl'
refused "escape scan of a quoted skipKernelTC" "Control.lean:5: skipKernelTC" "${scan[@]}"

while IFS='|' read -r body expected; do
  plant "$body"
  refused "escape scan of $expected" "Control.lean:5: $expected" "${scan[@]}"
done <<'PLANTED'
theorem plantedEscape : 1 = 2 := by admit|admit
theorem plantedEscape : True := by bv_decide|bv_decide
@[implemented_by id] def plantedEscape (n : Nat) : Nat := n|implemented_by
@[extern "planted"] opaque plantedEscape : Nat → Nat|extern
unsafe def plantedEscape : Nat := 0|unsafe
theorem plantedEscape : True := Lean.ofReduceBool _ _ rfl|ofReduceBool
theorem plantedEscape : True := Lean.trustCompiler|trustCompiler
theorem plantedEscape : True := by decide (config := { native := true })|native := true
set_option autoImplicit true|set_option autoImplicit
set_option relaxedAutoImplicit true|set_option relaxedAutoImplicit
set_option warningAsError false|set_option warningAsError
set_option maxRecDepth 100000|set_option maxRecDepth
set_option linter.unusedVariables false|set_option linter.unusedVariables
#eval IO.println "planted"|#eval
run_cmd pure ()|run_cmd
initialize plantedRef : IO.Ref Nat ← IO.mkRef 0|initialize
PLANTED

quoted=$'def «"» : Nat := 0\n\n@[implemented_by id] def plantedEscape (n : Nat) : Nat := n\n\n'
plant "${quoted}def «x\"» : Nat := 0"
refused "escape scan of an escape between quoted identifiers" "Control.lean:7: implemented_by" \
  "${scan[@]}"
plant 'def plantedEscape : String := s!"{toString "}" ++ sorry}"'
refused "escape scan of an escape inside an interpolation" "Control.lean:5: sorry" "${scan[@]}"
plant 'def plantedEscape : Lean.MetaM Unit := throwError "planted {(sorry : Nat)}"'
refused "escape scan of an escape inside a string another syntax interpolates" \
  "Control.lean:5: sorry" "${scan[@]}"
plant 'def plantedEscape := 1r"\" sorry "x"'
refused "escape scan of an escape after a numeral and a raw string" "Control.lean:5: sorry" \
  "${scan[@]}"
named=$'def Foo.r (s : String) : String := s\n\ndef plantedA := Foo.r"\\""\n\n'
named+=$'set_option autoImplicit true\n\ndef plantedB := Foo.r"\\""'
plant "$named"
refused "escape scan of a name running into a raw string" \
  "a name ending in r runs into a string" "${scan[@]}"
plant "#check'\"'"
refused "escape scan of a name running into a character" \
  "a name ending in a prime runs into a string" "${scan[@]}"
plant $'set_option genCtorIdx false in\ninductive Planted | a | b'
refused "escape scan of a hand-written constructor index" \
  "Control.lean:5: set_option genCtorIdx" "${scan[@]}"
plant $'set_option maxHeartbeats 400000 in\ntheorem plantedBudget : 1 = 1 := rfl'
accepted "escape scan of a heartbeat budget on one declaration" "${scan[@]}"

mkdir -p "$lakefile_dir"
printf 'name = "planted"\nmoreLinkArgs = ["-lplanted"]\n' > "$lakefile_dir/lakefile.toml"
printf 'def plantedDef : Nat := 0\n' > "$lakefile_dir/Planted.lean"
refused "escape scan of a lakefile's link argument" "lakefile.toml: key moreLinkArgs" \
  python3 -I "$tools/escape_scan.py" "$lakefile_dir"
printf 'name = "planted"\n\n[[lean_lib]]\nname = "Planted"\n' > "$lakefile_dir/lakefile.toml"
refused "escape scan of a lakefile that builds without the workspace's options" \
  "leanOptions lacks autoImplicit = false" python3 -I "$tools/escape_scan.py" "$lakefile_dir"

plant 'theorem plantedOrphan : 1 = 1 := rfl'
accepted "build of a module its root does not import" "${build[@]}"
refused "axiom gate on a module its root does not import" \
  "'Heka.Control' sits under 'Heka', which does not import it" \
  lake env bash "$tools/axioms.sh" heka:Heka

# A protected module over an unprotected one of its package.
plant_pair() {
  printf 'module\n\n@[expose] public section\n\n%s\n' "$2" > "$dep"
  printf 'module\n\npublic import Heka.ControlDep\n\n@[expose] public section\n\n%s\n' \
    "$1" > "$control"
}

fingerprints=(lake env python3 -I "$tools/fingerprints.py")
fingerprint_check=("${fingerprints[@]}" check "$record" Heka.Control -- Heka.Control)

# In the unprotected module, reached from the protected plantedClaim only through its constructor:
# the route the definitions in `Accepted`'s fields take.
prop_structure=$'structure PlantedProp (n : Nat) : Prop where\n  holds : plantedField n = n + 1'

# The check must refuse with exactly these diagnostics.
fingerprints_refused() {
  local what=$1
  shift
  local output expected
  if output=$("${fingerprint_check[@]}" 2>&1); then
    echo "control failed: $what was accepted" >&2
    exit 1
  fi
  expected=$(printf 'error: %s\n' "$@" | sort)
  if [[ $(grep '^error: ' <<<"$output" | sort) != "$expected" ]]; then
    echo "control failed: $what was refused without exactly:" >&2
    echo "$expected" >&2
    echo "$output" >&2
    exit 1
  fi
  echo "control: $what refused"
}

plant_pair $'def plantedSum (n m : Nat) : Nat := n - plantedDep m

def plantedExplicit (n : Nat) : Nat := n

def plantedKind (n : Nat) : Nat := n

def plantedWide : Nat := 18446744073709551617

def plantedGone : Nat := 0

theorem plantedFact : plantedSum 5 1 = 3 := rfl

theorem plantedRec : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (plantedRec n)

def plantedClaim (n : Nat) : Prop := PlantedProp n' \
  "$(printf '%s\n\n' 'def plantedDep (m : Nat) : Nat := m * 2' \
    'def plantedField (n : Nat) : Nat := n + 1' "$prop_structure")"
accepted "build of the fingerprinted pair" "${build[@]}"
accepted "fingerprint record of the pair" \
  "${fingerprints[@]}" record "$record" Heka.Control -- Heka.Control

plant_pair $'def plantedSum (a b : Nat) : Nat := a - plantedDep b

def plantedExplicit (k : Nat) : Nat := k

def plantedKind (k : Nat) : Nat := k

def plantedWide : Nat := 18446744073709551617

def plantedGone : Nat := 0

theorem plantedFact : plantedSum 5 1 = 3 := by decide

theorem plantedRec : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => by rw [Nat.add_succ, plantedRec n]

def plantedClaim (n : Nat) : Prop := PlantedProp n' \
  "$(printf '%s\n\n' 'def plantedDep (x : Nat) : Nat := x * 2' \
    'def plantedField (k : Nat) : Nat := k + 1' "$prop_structure")"
accepted "build of renamed binders and new proofs" "${build[@]}"
accepted "fingerprint check of renamed binders and new proofs" "${fingerprint_check[@]}"

plant_pair $'def plantedSum (n m : Nat) : Nat := n + plantedDep m

def plantedExplicit (n : Nat) : Nat := n

def plantedKind {n : Nat} : Nat := n

def plantedWide : Nat := 36893488147419103233

def plantedNew : Nat := 0

theorem plantedFact : plantedSum 5 1 = 8 := rfl

theorem plantedRec : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (plantedRec n)

def plantedClaim (n : Nat) : Prop := PlantedProp n' \
  "$(printf '%s\n\n' 'def plantedDep (m : Nat) : Nat := m * 3' \
    'def plantedField (n : Nat) : Nat := n + 2' "$prop_structure")"
accepted "build of changed definitions" "${build[@]}"
fingerprints_refused "fingerprint check of a changed body, binder kind, wide literal, dependency \
and Prop structure field, a new and a removed declaration" \
  "changed: plantedDep" "changed: plantedField" "changed: plantedKind" "changed: plantedSum" \
  "changed: plantedWide" "missing: plantedGone" "unrecorded: plantedNew"

plant_pair $'def plantedSum (m n : Nat) : Nat := n - plantedDep m

def plantedExplicit (n : Nat) : Nat := n

def plantedKind (n : Nat) : Nat := n

def plantedWide : Nat := 18446744073709551617

def plantedGone : Nat := 0

theorem plantedFact : plantedSum 5 1 = 0 := rfl

theorem plantedRec : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (plantedRec n)

def plantedClaim (n : Nat) : Prop := PlantedProp n' \
  "$(printf '%s\n\n' 'def plantedDep (m : Nat) : Nat := m * 2' \
    'def plantedField (n : Nat) : Nat := n + 1' "$prop_structure")"
accepted "build of swapped parameters" "${build[@]}"
fingerprints_refused "fingerprint check of swapped parameters" "changed: plantedSum"

plant 'def plantedLevels.{u, v} (α : Sort u) (_ : Sort v) : Sort u := α'
accepted "build of a definition over two universes" "${build[@]}"
accepted "fingerprint record of a definition over two universes" \
  "${fingerprints[@]}" record "$record" Heka.Control -- Heka.Control
plant 'def plantedLevels.{v, u} (α : Sort u) (_ : Sort v) : Sort u := α'
accepted "build of swapped universes" "${build[@]}"
fingerprints_refused "fingerprint check of swapped universes" "changed: plantedLevels"

# Under Lean's 64-bit `mixHash` the second body meets the hash of the first,
# by a number computed for it. No such number is known for SHA-256.
plant 'def plantedBound (n : Nat) : Nat := n - 1'
accepted "build of a definition to forge" "${build[@]}"
accepted "fingerprint record of a definition to forge" \
  "${fingerprints[@]}" record "$record" Heka.Control -- Heka.Control
plant 'def plantedBound (n : Nat) : Nat := n + nat_lit 1255181715981619994'
accepted "build of its forgery" "${build[@]}"
fingerprints_refused "fingerprint check of a body forged against a 64-bit hash" \
  "changed: plantedBound"

refused "fingerprint gate on a name that is not declared" \
  "'Heka.Nowhere' names neither a declaration nor a loaded module" \
  "${fingerprints[@]}" check "$record" Heka.Control -- Heka.Nowhere

plant 'abbrev plantedProof : 1 = 1 := rfl'
accepted "build of a proof stated as an abbreviation" "${build[@]}"
refused "fingerprint gate on a proof stated as an abbreviation" "'plantedProof' is a proof" \
  "${fingerprints[@]}" check "$record" Heka.Control -- plantedProof

# A theorem named outright is frozen by its statement: a new proof passes, a restated or deleted
# theorem does not.
stated_check=("${fingerprints[@]}" check "$record" Heka.Control -- plantedStated)
plant 'theorem plantedStated : 2 + 2 = 4 := rfl'
accepted "build of a theorem named outright" "${build[@]}"
accepted "fingerprint record of a theorem's statement" \
  "${fingerprints[@]}" record "$record" Heka.Control -- plantedStated
plant 'theorem plantedStated : 2 + 2 = 4 := by decide'
accepted "build of a theorem proved anew" "${build[@]}"
accepted "fingerprint check of a theorem proved anew" "${stated_check[@]}"
plant 'theorem plantedStated : 2 + 3 = 5 := rfl'
accepted "build of a theorem restated" "${build[@]}"
refused "fingerprint check of a theorem restated" "changed: plantedStated" "${stated_check[@]}"
plant 'theorem plantedOther : 2 + 2 = 4 := rfl'
accepted "build of a theorem deleted" "${build[@]}"
refused "fingerprint check of a theorem deleted" \
  "'plantedStated' names neither a declaration nor a loaded module" "${stated_check[@]}"

plant 'theorem plantedSum : 12345 + 1 = 12346 := rfl'
accepted "build of a theorem to export" "${build[@]}"
accepted "export of the theorem" export_control
accepted "kernels on the theorem's export" "${kernels[@]}"
if [[ $(grep -c '"natVal":"12346"' "$export_file") != 1 ]]; then
  echo "control failed: the export holds the literal 12346 other than once" >&2
  exit 1
fi
perl -pi -e 's/"natVal":"12346"/"natVal":"12347"/' "$export_file"
refused "Lean's kernel on an export whose statement was changed" \
  "Lean default kernel rejects the solution" "${kernels[@]}"
refused "nanoda on an export whose statement was changed" "error: nanoda refuses the export" \
  "${kernels[@]}"

# A lockfile resolving the five transcribed crates to $1,
# hekate-math to $2 and, where given, hekate-keccak to $3.
lock() {
  local crate source=${tie_source:-registry+https://github.com/rust-lang/crates.io-index}
  for crate in hekate-core hekate-crypto hekate-gadgets hekate-program hekate-verifier; do
    printf '[[package]]\nname = "%s"\nversion = "%s"\nsource = "%s"\n\n' "$crate" "$1" "$source"
  done
  printf '[[package]]\nname = "hekate-math"\nversion = "%s"\n' "$2"
  if [[ -n ${3:-} ]]; then
    printf '\n[[package]]\nname = "hekate-keccak"\nversion = "%s"\nsource = "%s"\n' "$3" "$source"
  fi
}

# The version tie's layout: hekate's model of version $1, whose tree resolves hekate-math to $4,
# hekate-keccak's model of version $5, and heka linking hekate $2, hekate-math $3 and
# hekate-keccak $6.
tie_layout() {
  rm -rf "$tie"
  mkdir -p "$tie/heka/formal/tools" "$tie/hekate/formal" "$tie/hekate/hekate-keccak/formal"
  cp "$tools/versions.py" "$tie/heka/formal/tools/"
  printf '%s\n' '{"version": "1.3.0", "packagesDir": ".lake/packages",' \
    '"packages": [{"type": "path", "name": "hekate", "dir": "../../hekate/formal"},' \
    '{"type": "path", "name": "«hekate-keccak»", "dir": "../../hekate/hekate-keccak/formal"}]}' \
    > "$tie/heka/formal/lake-manifest.json"
  printf 'name = "hekate"\nversion = "%s"\n' "$1" > "$tie/hekate/formal/lakefile.toml"
  printf 'name = "hekate-keccak"\nversion = "%s"\n' "$5" \
    > "$tie/hekate/hekate-keccak/formal/lakefile.toml"
  lock "$2" "$3" "$6" > "$tie/heka/Cargo.lock"
  lock "$1" "$4" > "$tie/hekate/Cargo.lock"
}

tie_check=(python3 -I "$tie/heka/formal/tools/versions.py")
tie_layout 0.40.0 0.40.0 0.13.0 0.13.0 0.13.0 0.13.0
accepted "version tie on matching releases" "${tie_check[@]}"
tie_layout 0.40.0 0.39.0 0.13.0 0.13.0 0.13.0 0.13.0
refused "version tie on a hekate behind the model" \
  "heka links hekate-core 0.39.0, the hekate model transcribes 0.40.0" "${tie_check[@]}"
tie_layout 0.40.0 0.40.0 0.12.1 0.13.0 0.13.0 0.13.0
refused "version tie on another hekate-math" \
  "heka links hekate-math 0.12.1, the model's hekate resolves 0.13.0" "${tie_check[@]}"
tie_layout 0.40.0 0.40.0 0.13.0 0.13.0 0.13.0 0.12.0
refused "version tie on a hekate-keccak behind its model" \
  "heka links hekate-keccak 0.12.0, the hekate-keccak model transcribes 0.13.0" "${tie_check[@]}"
tie_source=git+https://example.invalid/hekate tie_layout 0.40.0 0.40.0 0.13.0 0.13.0 0.13.0 0.13.0
refused "version tie on a hekate of the model's version from elsewhere" \
  "heka links hekate-core from git+https://example.invalid/hekate, neither crates.io nor a commit" \
  "${tie_check[@]}"

# The layout's hekate as a git checkout of one commit, with heka's lock naming it or another commit.
tie_layout 0.40.0 0.40.0 0.13.0 0.13.0 0.13.0 0.13.0
git -C "$tie/hekate" init -q
git -C "$tie/hekate" -c user.name=control -c user.email=control@example.invalid \
  commit -q --allow-empty -m control
tie_head=$(git -C "$tie/hekate" rev-parse HEAD)
tie_other=0000000000000000000000000000000000000000
tie_source="git+https://example.invalid/hekate?rev=$tie_head#$tie_head" \
  lock 0.40.0 0.13.0 0.13.0 > "$tie/heka/Cargo.lock"
accepted "version tie on the commit the model's checkout stands at" "${tie_check[@]}"
tie_source="git+https://example.invalid/hekate?rev=$tie_other#$tie_other" \
  lock 0.40.0 0.13.0 0.13.0 > "$tie/heka/Cargo.lock"
refused "version tie on another commit than the model's checkout stands at" \
  "heka links hekate-core from commit $tie_other, its model's checkout stands at $tie_head" \
  "${tie_check[@]}"

# A crate whose library is $1, a configuration naming it, and a Lean file citing $2.
pins_layout() {
  rm -rf "$pinned"
  mkdir -p "$pinned/plant/src" "$pinned/lean"
  printf '%s\n' "$1" > "$pinned/plant/src/lib.rs"
  printf '[crates]\nplant = { path = "plant" }\n' > "$pinned/pins.toml"
  printf '/-! Follows %s. -/\n' "$2" > "$pinned/lean/Cite.lean"
}

pins_on() {
  python3 -I "$tools/pins.py" "$1" "$pin_record" "$pinned/pins.toml" "$pinned/lean"
}

planted_item=$'pub struct Planted;\n\nimpl Planted {\n'
planted_item+=$'    pub fn value() -> u8 {\n        1\n    }\n}'
pins_layout "$planted_item" '`plant::Planted::value`'
accepted "pin record of a planted item" pins_on record
pins_layout $'pub struct Planted;\n\n// Reformatted.\nimpl Planted { pub fn value() -> u8 { 1 } }' \
  '`plant::Planted::value`'
accepted "pin check of the item reformatted and commented" pins_on check
pins_layout "${planted_item/1/2}" '`plant::Planted::value`'
refused "pin check of a changed item" "error: changed: plant::Planted::value" pins_on check
pins_layout "$planted_item" '`plant::Planted::absent`'
refused "pin check of a citation to no item" "0 impl items named absent for Planted" pins_on check
pins_layout $'pub struct Planted;\n\npub mod other {\n    pub struct Planted;\n}' \
  '`Planted::value`'
refused "pin check of a name two modules define" "Planted is defined in" pins_on check
pins_layout "$planted_item" '`Nowhere::value`'
refused "pin check of a name no crate defines" "Nowhere is defined in no configured crate" \
  pins_on check
pins_layout "$planted_item" 'nothing'
refused "pin check of files that cite nothing" "no citation of a configured crate" pins_on check

fib=$(cargo metadata --format-version 1 --no-deps --offline \
  --manifest-path "$formal/../hkc/tests/programs/Cargo.toml" | python3 -I -c 'import json, sys
metadata = json.load(sys.stdin)
print(metadata["target_directory"] + "/heka/" + metadata["packages"][0]["name"] + "/fib")')
refused "mutation run past its budget" "the checks passed their budget of 0 s" \
  "$bin/heka-mutants" --seconds 0 "$fib"

# hkc pins an id only where heka-check exits 0, and refusing must not exit 0.
exits() {
  local want=$1 what=$2 expected=$3
  shift 3
  local output status=0
  output=$("$@" 2>&1) || status=$?
  if ((status != want)) || ! grep -qF -- "$expected" <<<"$output"; then
    echo "control failed: $what exited $status, not $want with '$expected':" >&2
    echo "$output" >&2
    exit 1
  fi
  echo "control: $what exited $want"
}

sed 's/:always 31]/:always 30]/' "$fib.certificate" > "$broken"
if cmp -s "$fib.certificate" "$broken"; then
  echo "control failed: fib's certificate holds no group of 31 roots to break" >&2
  exit 1
fi
exits 1 "heka-check on a certificate it refuses" "heka-check: refused:" \
  "$bin/heka-check" "$fib.stage" "$fib.preimage" "$broken"
exits 2 "heka-check on a file it cannot read" "no such file" \
  "$bin/heka-check" "$fib.stage" "$fib.preimage" "$fib.absent"
