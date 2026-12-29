-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

import Lean

/-!
# The fingerprint gate

The kernel checks every proof against the definitions it is about, and nothing checks that those
definitions still mean what was reviewed: the fingerprints freeze them.
`lake env python3 -I tools/fingerprints.py (check|record) RECORD ROOT... -- NAME...` runs the gate
from `formal/`, after a build, and hashes with SHA-256 the terms this walk writes.

`ROOT` is a module to load. Each `NAME` is either a declaration or a module prefix, which stands
for every declaration in the modules under it. From these the gate follows each constant a type
or a value names, and an inductive type's constructors, through the packages the names sit in. A
proof is neither frozen nor followed, since the kernel checks it: a theorem, or a definition whose
type is a proposition, such as the functional Lean generates for a theorem proved by recursion. A
constructor is never a proof, since a `Prop` structure's meaning lives in its fields.

A theorem named outright is frozen by its statement alone. The gate hashes its type and follows
none of the constants it names, which keeps an end theorem's claim fixed while the definitions it
is about change under its proof, and refuses it once it is deleted or restated.

A fingerprint hashes a declaration's kind, type, value and universe names, and an inductive
type's shape. It ignores binder names and metadata, and keeps binder kinds, order, universe levels
and every digit of a literal. `record` writes one `<hash> <name>` line per declaration to `RECORD`;
`check` names each declaration whose fingerprint changed, appeared or vanished. A change lands
with its recorded decision, never as a record rewritten to make the gate pass, and a toolchain
bump, which may change the hash, is recorded the same way.

The walk writes each distinct subterm on a line of its own, a word for its kind and then
its parts. `@n` stands for the subterm on line n. Names and strings are written in
hexadecimal, which leaves `@` to these references. `= @n NAME` names the declaration that
stands on line n. Lines are counted from 0, and those that open with `=` are not counted.
-/

open Lean System

/-- An expression compared by `Expr.equal`. `BEq Expr` ignores binder kinds, and a cache keyed
by it would give an implicit binder the fingerprint of an explicit one. -/
structure Exact where
  expr : Expr

instance : BEq Exact := ⟨fun a b => a.expr.equal b.expr⟩

instance : Hashable Exact := ⟨fun a => a.expr.hash⟩

/-- The walk's memory: the line of each distinct subterm, how many lines there are,
and the constants named by subterms written since the last declaration. -/
structure Walk where
  lines : Std.HashMap Exact Nat := {}
  count : Nat := 0
  named : Array Name := #[]

abbrev WalkM := StateT Walk MetaM

/-- Writes `parts` as the next line and gives its number. -/
def put (parts : List String) : WalkM Nat := do
  IO.println (" ".intercalate parts)
  modifyGet fun w => (w.count, { w with count := w.count + 1 })

def ref (line : Nat) : String := s!"@{line}"

/-- A string's bytes in hexadecimal, after an `x`. -/
def hex (s : String) : String :=
  s.toUTF8.foldl (init := "x") fun text byte =>
    (text.push (byte.toNat / 16).digitChar).push (byte.toNat % 16).digitChar

/-- A name's parts from its root on, a string in hexadecimal and a number in decimal. -/
def path : Name → String
  | .anonymous => "_"
  | .str parent s => s!"{path parent}.{hex s}"
  | .num parent n => s!"{path parent}.{n}"

def paths (names : List Name) : String := s!"[{",".intercalate (names.map path)}]"

def level : Level → String
  | .zero => "0"
  | .succ u => s!"succ({level u})"
  | .max u v => s!"max({level u},{level v})"
  | .imax u v => s!"imax({level u},{level v})"
  | .param name => s!"param({path name})"
  | .mvar id => s!"mvar({path id.name})"

def binder : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict"
  | .instImplicit => "instance"

def safety : DefinitionSafety → String
  | .safe => "safe"
  | .partial => "partial"
  | _ => "unsafe"

/-- The line of `e`, written unless an equal subterm stands on one. -/
partial def shape (e : Expr) : WalkM Nat := do
  if let some line := (← get).lines[(⟨e⟩ : Exact)]? then
    return line
  let line ← match e with
    | .bvar i => put ["bvar", toString i]
    | .fvar id => put ["fvar", path id.name]
    | .mvar id => put ["mvar", path id.name]
    | .sort u => put ["sort", level u]
    | .const n us => do
      modify fun w => { w with named := w.named.push n }
      put ("const" :: path n :: us.map level)
    | .app f a => put ["app", ref (← shape f), ref (← shape a)]
    | .lam _ t b bi => put ["lam", binder bi, ref (← shape t), ref (← shape b)]
    | .forallE _ t b bi => put ["forall", binder bi, ref (← shape t), ref (← shape b)]
    | .letE _ t v b _ => put ["let", ref (← shape t), ref (← shape v), ref (← shape b)]
    | .lit (.natVal n) => put ["nat", toString n]
    | .lit (.strVal s) => put ["string", hex s]
    | .mdata _ inner => shape inner
    | .proj s i inner => put ["proj", path s, toString i, ref (← shape inner)]
  modify fun w => { w with lines := w.lines.insert ⟨e⟩ line }
  return line

/-- The line of a declaration other than a theorem or the quotient, and the constants it stands for
beyond those its type and value name: an inductive type's constructors and the types of its mutual block. -/
def fingerprint (ci : ConstantInfo) : WalkM (Option (Nat × List Name)) := do
  let levels := paths ci.levelParams
  match ci with
  | .defnInfo v =>
    let parts := ["def", levels, safety v.safety, ref (← shape v.type), ref (← shape v.value)]
    return some (← put parts, [])
  | .opaqueInfo v =>
    let parts := ["opaque", levels, toString v.isUnsafe, ref (← shape v.type),
      ref (← shape v.value)]
    return some (← put parts, [])
  | .axiomInfo v =>
    return some (← put ["axiom", levels, toString v.isUnsafe, ref (← shape v.type)], [])
  | .inductInfo v =>
    let parts := ["inductive", levels, toString v.numParams, toString v.numIndices, paths v.ctors,
      paths v.all, toString v.isUnsafe, ref (← shape v.type)]
    return some (← put parts, v.ctors ++ v.all)
  | .ctorInfo v =>
    let parts := ["constructor", levels, path v.induct, toString v.cidx, toString v.numParams,
      toString v.numFields, toString v.isUnsafe, ref (← shape v.type)]
    return some (← put parts, [v.induct])
  | .recInfo v =>
    let mut parts := ["recursor", levels, paths v.all, toString v.numParams, toString v.numIndices,
      toString v.numMotives, toString v.numMinors, toString v.k, toString v.isUnsafe,
      ref (← shape v.type)]
    for rule in v.rules do
      parts := parts ++ [path rule.ctor, toString rule.nfields, ref (← shape rule.rhs)]
    return some (← put parts, v.all)
  | .thmInfo _ | .quotInfo _ => return none

/-- The line of a theorem named outright: its statement
alone, none of the constants it names followed. -/
def stated (ci : ConstantInfo) : WalkM Nat := do
  put ["theorem", paths ci.levelParams, ref (← shape ci.type)]

/-- Names the declaration that stands on `line`. A line break in
the name would let one declaration write the entry of another. -/
def entry (name : Name) (line : Nat) : WalkM Unit := do
  let text := name.toString
  if text.contains '\n' then
    throwError "'{name}' holds a line break, which no line of the record can"
  IO.println s!"= {ref line} {text}"

/-- A theorem, or a definition whose type is a proposition. -/
def isProof (ci : ConstantInfo) : MetaM Bool :=
  match ci with
  | .thmInfo _ => return true
  | .defnInfo _ | .opaqueInfo _ => Meta.isProp ci.type
  | .axiomInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => return false

/-- Writes every declaration reached from the pending names: a name outside
the packages `own` accepts, a proof and a name seen before are passed over. -/
partial def reach (own : Name → Bool) : List Name → NameSet → WalkM Unit
  | [], _ => return
  | name :: rest, seen => do
    if seen.contains name || !own name then
      return ← reach own rest seen
    let some ci := (← getEnv).toKernelEnv.find? name
      | throwError "'{name}' is named but not declared"
    let seen := seen.insert name
    if ← isProof ci then
      return ← reach own rest seen
    match ← fingerprint ci with
    | none => reach own rest seen
    | some (line, also) =>
      entry name line
      let named := (← get).named.toList
      modify fun w => { w with named := #[] }
      reach own (named ++ also ++ rest) seen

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

/-- Writes each declaration the arguments reach, then each theorem
named outright by its statement alone, its proof unread. -/
def protect (args : List Name) : WalkM Unit := do
  let env ← getEnv
  let theorems := args.filterMap fun arg =>
    match env.find? arg with
    | some (.thmInfo v) => some v
    | _ => none
  let resolved ← (args.filter fun arg => !theorems.any (·.name == arg)).mapM fun arg => resolve arg
  let roots := (resolved.flatMap (·.1)).toArray.qsort (·.toString < ·.toString)
  let packages := resolved.map (·.2)
  let own : Name → Bool := fun name =>
    match env.getModuleIdxFor? name with
    | some idx => packages.contains env.header.moduleNames[idx.toNat]!.getRoot
    | none => false
  reach own roots.toList {}
  for v in theorems do
    entry v.name (← stated (.thmInfo v))

def main (args : List String) : IO UInt32 := do
  let projectPath :: rest := args
    | IO.eprintln "usage: Fingerprints.lean PATH ROOT... -- NAME..."
      return 2
  let roots := rest.takeWhile (· != "--")
  let names := (rest.dropWhile (· != "--")).drop 1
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
  try
    discard <| (((protect (names.map String.toName)).run' {}).run' {} {}).toIO context { env }
    return 0
  catch e =>
    IO.eprintln s!"error: {e}"
    return 1
