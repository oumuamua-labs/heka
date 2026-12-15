-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

import Lean

/-!
# The fingerprint gate

The kernel checks every proof against the definitions it is about, and nothing checks that those
definitions still mean what was reviewed: the fingerprints freeze them.
`lake env bash tools/fingerprints.sh (check|record) RECORD ROOT... -- NAME...` runs the gate from
`formal/`, after a build.

`ROOT` is a module to load. Each `NAME` is either a declaration or a module prefix, which stands
for every declaration in the modules under it. From these the gate follows each constant a type
or a value names, and an inductive type's constructors, through the packages the names sit in. A
proof is neither frozen nor followed, since the kernel checks it: a theorem, or a definition whose
type is a proposition, such as the functional Lean generates for a theorem proved by recursion. A
constructor is never a proof, since a `Prop` structure's meaning lives in its fields.

A theorem named outright is frozen by its statement alone. The gate hashes its type and follows
none of the constants it names, which keeps an end theorem's claim fixed while the definitions it
is about change under its proof, and refuses it once it is deleted or restated.

A fingerprint hashes a declaration's kind, type, value and universe count, and an inductive
type's shape. It ignores binder names and metadata, and keeps binder kinds, order, universe levels
and every limb of a literal. `record` writes one `<hash> <name>` line per declaration to `RECORD`;
`check` names each declaration whose fingerprint changed, appeared or vanished. A change lands
with its recorded decision, never as a record rewritten to make the gate pass, and a toolchain
bump, which may change the hash, is recorded the same way.
-/

open Lean System

/-- An expression compared by `Expr.equal`. `BEq Expr` ignores binder kinds, and a cache keyed
by it would give an implicit binder the fingerprint of an explicit one. -/
structure Exact where
  expr : Expr

instance : BEq Exact := ⟨fun a b => a.expr.equal b.expr⟩

instance : Hashable Exact := ⟨fun a => a.expr.hash⟩

/-- The walk's memory: each distinct subterm's hash, and the constants named by subterms hashed
since the last declaration. -/
structure Walk where
  cache : Std.HashMap Exact UInt64 := {}
  named : Array Name := #[]

def mix (parts : List UInt64) : UInt64 :=
  parts.foldl mixHash 0

def binderTag : BinderInfo → UInt64
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

/-- A natural number's hash over every 64-bit limb, where `hash` keeps the lowest alone. -/
partial def natHash (n : Nat) : UInt64 :=
  if n == 0 then 0 else mixHash n.toUInt64 (natHash (n >>> 64))

def literalHash : Literal → UInt64
  | .natVal n => mixHash 1 (natHash n)
  | .strVal s => mixHash 2 (hash s)

partial def shape (e : Expr) : StateM Walk UInt64 := do
  if let some h := (← get).cache[(⟨e⟩ : Exact)]? then
    return h
  let h ← match e with
    | .bvar i => pure (mix [1, hash i])
    | .fvar id => pure (mix [2, hash id.name])
    | .mvar id => pure (mix [3, hash id.name])
    | .sort u => pure (mix [4, hash u])
    | .const n us => do
      modify fun w => { w with named := w.named.push n }
      pure (mix [5, hash n, hash us])
    | .app f a => pure (mix [6, ← shape f, ← shape a])
    | .lam _ t b bi => pure (mix [7, binderTag bi, ← shape t, ← shape b])
    | .forallE _ t b bi => pure (mix [8, binderTag bi, ← shape t, ← shape b])
    | .letE _ t v b _ => pure (mix [9, ← shape t, ← shape v, ← shape b])
    | .lit l => pure (mix [10, literalHash l])
    | .mdata _ inner => shape inner
    | .proj s i inner => pure (mix [11, hash s, hash i, ← shape inner])
  modify fun w => { w with cache := w.cache.insert ⟨e⟩ h }
  return h

/-- The fingerprint of a declaration other than a theorem or the quotient, and the constants it
stands for beyond those its type and value name: an inductive type's constructors and the types
of its mutual block. -/
def fingerprint (ci : ConstantInfo) : StateM Walk (Option (UInt64 × List Name)) := do
  let levels := hash ci.levelParams.length
  match ci with
  | .defnInfo v =>
    return some (mix [21, levels, hash v.safety.ctorIdx, ← shape v.type, ← shape v.value], [])
  | .opaqueInfo v =>
    return some (mix [22, levels, hash v.isUnsafe, ← shape v.type, ← shape v.value], [])
  | .axiomInfo v => return some (mix [23, levels, hash v.isUnsafe, ← shape v.type], [])
  | .inductInfo v =>
    let parts := [24, levels, hash v.numParams, hash v.numIndices, hash v.ctors, hash v.all,
      hash v.isUnsafe, ← shape v.type]
    return some (mix parts, v.ctors ++ v.all)
  | .ctorInfo v =>
    let parts := [25, levels, hash v.induct, hash v.cidx, hash v.numParams, hash v.numFields,
      hash v.isUnsafe, ← shape v.type]
    return some (mix parts, [v.induct])
  | .recInfo v =>
    let mut parts := [26, levels, hash v.all, hash v.numParams, hash v.numIndices,
      hash v.numMotives, hash v.numMinors, hash v.k, hash v.isUnsafe, ← shape v.type]
    for rule in v.rules do
      parts := parts ++ [hash rule.ctor, hash rule.nfields, ← shape rule.rhs]
    return some (mix parts, v.all)
  | .thmInfo _ | .quotInfo _ => return none

/-- The fingerprint of a theorem named outright: its
statement alone, none of the constants it names followed. -/
def stated (ci : ConstantInfo) : StateM Walk UInt64 := do
  return mix [27, hash ci.levelParams.length, ← shape ci.type]

/-- A theorem, or a definition whose type is a proposition. -/
def isProof (ci : ConstantInfo) : MetaM Bool :=
  match ci with
  | .thmInfo _ => return true
  | .defnInfo _ | .opaqueInfo _ => Meta.isProp ci.type
  | .axiomInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => return false

/-- Every declaration reached from the pending names, with its fingerprint: a name outside the
packages `own` accepts, a proof and a name seen before are passed over. -/
partial def reach (own : Name → Bool) :
    List Name → NameSet → Walk → Array (Name × UInt64) → MetaM (Array (Name × UInt64))
  | [], _, _, prints => return prints
  | name :: rest, seen, walk, prints => do
    if seen.contains name || !own name then
      return ← reach own rest seen walk prints
    let some ci := (← getEnv).toKernelEnv.find? name
      | throwError "'{name}' is named but not declared"
    let seen := seen.insert name
    if ← isProof ci then
      return ← reach own rest seen walk prints
    let (result, walk) := (fingerprint ci).run walk
    match result with
    | none => reach own rest seen walk prints
    | some (h, also) =>
      let pending := walk.named.toList ++ also ++ rest
      reach own pending seen { walk with named := #[] } (prints.push (name, h))

/-- The declarations a `NAME` argument stands for, and the package it sits in. -/
def resolve (arg : Name) : MetaM (List Name × Name) := do
  let env ← getEnv
  let modules := env.header.moduleNames.filter (arg.isPrefixOf ·)
  match env.find? arg, modules.isEmpty with
  | some _, false => throwError "'{arg}' names both a declaration and a module"
  | none, true => throwError "'{arg}' names neither a declaration nor a loaded module"
  | some ci, true =>
    if ← isProof ci then
      throwError "'{arg}' is a proof, which the gate does not freeze"
    let some idx := env.getModuleIdxFor? arg
      | throwError "'{arg}' is declared in no loaded module"
    return ([arg], env.header.moduleNames[idx.toNat]!.getRoot)
  | none, false =>
    let members := env.constants.fold (init := #[]) fun acc name ci =>
      match env.getModuleIdxFor? name with
      | some idx => if arg.isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push ci else acc
      | none => acc
    let defs ← members.filterM fun ci => return !(← isProof ci)
    return (defs.toList.map (·.name), arg.getRoot)

/-- Each declaration the arguments reach, by name, with its
fingerprint in hexadecimal; a theorem named outright with
the fingerprint of its statement alone, its proof unread. -/
def protect (args : List Name) : MetaM (Array (String × String)) := do
  let env ← getEnv
  let theorems := args.filterMap fun arg =>
    match env.find? arg with
    | some (.thmInfo v) => some (arg, ((stated (.thmInfo v)).run {}).1)
    | _ => none
  let resolved ← (args.filter fun arg => !theorems.any (·.1 == arg)).mapM resolve
  let roots := (resolved.flatMap (·.1)).toArray.qsort (·.toString < ·.toString)
  let packages := resolved.map (·.2)
  let own : Name → Bool := fun name =>
    match env.getModuleIdxFor? name with
    | some idx => packages.contains env.header.moduleNames[idx.toNat]!.getRoot
    | none => false
  let prints := (← reach own roots.toList {} {} #[]) ++ theorems.toArray
  if prints.isEmpty then
    throwError "{args} reach no declaration"
  let lines := prints.map fun (name, h) => (name.toString, hex h)
  return lines.qsort (·.1 < ·.1)
where
  hex (h : UInt64) : String :=
    let digits := Nat.toDigits 16 h.toNat
    String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- The record read back, name to fingerprint. -/
def parseRecord (text : String) : Except String (Std.HashMap String String) := do
  let lines := text.splitOn "\n"
  let hexDigit := fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')
  let mut entries : Std.HashMap String String := {}
  for (line, number) in lines.zip (List.range' 1 lines.length) do
    if line.isEmpty then
      continue
    let (h, name) ← match line.splitOn " " with
      | h :: nameParts@(_ :: _) => pure (h, " ".intercalate nameParts)
      | _ => throw s!"line {number} is not '<hash> <name>': '{line}'"
    unless h.length == 16 && h.all hexDigit && !name.isEmpty do
      throw s!"line {number} is not '<16 hex digits> <name>': '{line}'"
    if entries.contains name then
      throw s!"line {number} records '{name}' a second time"
    entries := entries.insert name h
  return entries

def main (args : List String) : IO UInt32 := do
  let usage := "usage: fingerprints.sh (check|record) RECORD ROOT... -- NAME..."
  let projectPath :: mode :: recordPath :: rest := args
    | IO.eprintln usage
      return 2
  let roots := rest.takeWhile (· != "--")
  let names := (rest.dropWhile (· != "--")).drop 1
  unless (mode == "check" || mode == "record") && !roots.isEmpty && !names.isEmpty do
    IO.eprintln usage
    return 2
  let parsed := (roots ++ names).map fun arg => (arg, arg.toName)
  if let some (arg, _) := parsed.find? (·.2.isAnonymous) then
    IO.eprintln s!"error: '{arg}' is not a module or declaration name"
    return 1
  let builtin ← getBuiltinSearchPath (← findSysroot)
  searchPathRef.set (SearchPath.parse projectPath ++ builtin)
  let env ← try importModules (roots.toArray.map fun r => { module := r.toName }) {}
    catch e =>
      IO.eprintln s!"error: cannot load {roots}: {e}"
      return 1
  let context : Core.Context := {
    fileName := "<fingerprints>"
    fileMap := default
    maxHeartbeats := 0
  }
  let lines ← try
      let (lines, _) ← ((protect (names.map String.toName)).run' {} {}).toIO context { env }
      pure lines
    catch e =>
      IO.eprintln s!"error: {e}"
      return 1
  if mode == "record" then
    IO.FS.writeFile recordPath (String.join (lines.toList.map fun (name, h) => s!"{h} {name}\n"))
    IO.println s!"fingerprints: recorded {lines.size} declarations reached from {names}"
    return 0
  unless ← FilePath.pathExists recordPath do
    IO.eprintln s!"error: no record at {recordPath}"
    return 1
  let recorded ← match parseRecord (← IO.FS.readFile recordPath) with
    | .ok recorded => pure recorded
    | .error msg =>
      IO.eprintln s!"error: {recordPath}: {msg}"
      return 1
  let reached := Std.HashMap.ofList lines.toList
  let mut differ := 0
  for (name, h) in lines do
    match recorded[name]? with
    | some r =>
      unless r == h do
        IO.eprintln s!"error: changed: {name}"
        differ := differ + 1
    | none =>
      IO.eprintln s!"error: unrecorded: {name}"
      differ := differ + 1
  let vanished := (recorded.toArray.filter fun (name, _) => !reached.contains name).map (·.1)
  for name in vanished.qsort (· < ·) do
    IO.eprintln s!"error: missing: {name}"
    differ := differ + 1
  if differ == 0 then
    IO.println s!"fingerprints: {lines.size} declarations reached from {names} match {recordPath}"
    return 0
  IO.eprintln s!"fingerprints: {differ} declarations differ from {recordPath}"
  return 1
