-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

import Lean

/-!
# The axiom gate

Every declaration of the build may rest on `propext`, `Classical.choice` and `Quot.sound` alone,
each the axiom the toolchain's `Init` declares under that name, and this gate checks it.
`lake env bash tools/axioms.sh DIR:ROOT...` runs it from `formal/`, after a build, where `ROOT` is
a module and `DIR` the package directory its source sits under. Every module with a source file
under a root must be in the root's import closure: the build compiles every such file, and one the
root does not import would never reach this check. Every constant those modules declare is
checked, auxiliary ones included. The launcher loads this checker from the toolchain alone, then
points it at the built modules.

One walk over a shared visited set gathers every axiom reachable from all the declarations at
once, following the edges `collectAxioms` follows, where a call per declaration would walk each
declaration's closure afresh. When none of those axioms is foreign, no declaration depends on a
foreign one. Otherwise `collectAxioms` runs per declaration to name each one that does. Both read
bodies, and `importModules` at its default private level loads every body, theorems' included.

The gate also refuses every constant of heka's packages and of hekate's models that compiles to
other code than the kernel checks: one with an `implemented_by` or an `extern` implementation, or
an unsafe one. Such code changes only the binary hkc runs, never a proof, and it hides from the
escape scan where a metaprogram attaches it. The one such constant it admits is the `T.ctorIdx`
Lean generates for an inductive type of two or more constructors, whose value gives each
constructor its index and whose implementation reads that index off the object's tag. Lean
generates no such implementation for one constructor, whose object may carry no tag.

A function a `@[csimp]` theorem replaces also compiles to other code, its replacement, and
the gate leaves it, since the theorem proves the two equal and the kernel checks that proof.
-/

open Lean System

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- A root of the gate: its module, and the package directory its source sits under. -/
structure Root where
  dir : FilePath
  module : Name

def Root.parse (arg : String) : Except String Root :=
  match arg.splitOn ":" with
  | [dir, module] =>
    if dir.isEmpty || module.isEmpty then
      .error s!"root '{arg}' is not DIR:MODULE"
    else
      .ok { dir := dir, module := module.toName }
  | _ => .error s!"root '{arg}' is not DIR:MODULE"

/-- The modules with a source file under the root: its own file, and every `.lean` file in the
directory of the same name. -/
def Root.sources (root : Root) : IO (Array Name) := do
  let base := root.module.components.foldl (fun path part => path / part.toString) root.dir
  let file := base.addExtension "lean"
  unless ← file.pathExists do
    throw (IO.userError s!"root '{root.module}' has no source file {file}")
  let depth := (root.dir.components.filter (!·.isEmpty)).length
  let mut modules := #[root.module]
  if ← base.isDir then
    for entry in ← base.walkDir do
      let parts := ((entry.withExtension "").components.filter (!·.isEmpty)).drop depth
      let hidden := parts.any (·.startsWith ".")
      if entry.extension == some "lean" && !hidden && !(← entry.isDir) then
        modules := modules.push (parts.foldl Name.str .anonymous)
  return modules

def standardAxioms : IO (List (Name × AxiomVal)) := do
  let env ← importModules #[{ module := `Init }] {}
  allowed.mapM fun name => do
    let some (.axiomInfo info) := env.find? name
      | throw (IO.userError s!"the toolchain's Init declares no axiom '{name}'")
    return (name, info)

instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

/-- The axiom is outside the allowed three, or an allowed name whose declaration differs from
`Init`'s. -/
def foreign (env : Environment) (expected : List (Name × AxiomVal)) (ax : Name) : Bool :=
  match expected.lookup ax, env.find? ax with
  | some standard, some (.axiomInfo found) =>
    !(found.type == standard.type && found.levelParams == standard.levelParams &&
      found.isUnsafe == standard.isUnsafe)
  | _, _ => true

/-- Each foreign axiom `name` depends on, by `collectAxioms`. -/
def violations (env : Environment) (expected : List (Name × AxiomVal)) (name : Name) :
    List Name :=
  let (axioms, _) := (collectAxioms (m := StateM Environment) name).run env
  axioms.toList.filter (foreign env expected)

/-- The packages whose constants heka-check, stage-run and
heka-mutants compile from source, hekate's models included. -/
def compiled : List Name :=
  [`Heka, `Main, `StageRun, `HekaTests, `Statement, `Hekate, `HekateKeccak]

/-- Whether `ci` reads the object tag of its last argument
and nothing else, the body Lean gives `T.ctorIdx._impl`. -/
def tagRead (ci : ConstantInfo) : Bool :=
  match ci.value? (allowOpaque := true) with
  | some v =>
    let body := v.getLambdaBody
    body.isAppOfArity ``getObjTagNat 2 && body.appArg! == .bvar 0
  | none => false

/-- Whether `ci` is the `T.ctorIdx` Lean generates for a `T`
of two or more constructors: a cases on its argument giving
each constructor its index, implemented by a `T.ctorIdx._impl`
of its type that reads the object tag (`tagRead`). -/
def ctorIndex (env : Environment) (ci : ConstantInfo) : Bool :=
  match ci.name, ci.value?, Compiler.implementedByAttr.getParam? env ci.name with
  | .str ind "ctorIdx", some v, some impl =>
    match env.find? ind, env.find? impl with
    | some (.inductInfo info), some implInfo =>
      let body := v.getLambdaBody
      let major := info.numParams + 1 + info.numIndices
      let alts := body.getAppArgs.toList.drop (body.getAppNumArgs - info.numCtors)
      info.numCtors ≥ 2 && impl == .str ci.name "_impl" && implInfo.type == ci.type &&
        tagRead implInfo && body.getAppFn.constName? == some (.str ind "casesOn") &&
        body.getAppArgs[major]? == some (.bvar 0) && alts.length == info.numCtors &&
        (alts.zipIdx.all fun (alt, k) => alt.getLambdaBody == .lit (.natVal k))
    | _, _ => false
  | _, _, _ => false

/-- How constant `ci` compiles to other code than the kernel
checks: an `implemented_by` or `extern` body, or unsafety,
Lean's own constructor index and its `_impl` aside. -/
def compilerEscape (env : Environment) (ci : ConstantInfo) : Option String :=
  let generated := match ci.name with
    | .str index "_impl" => (env.find? index).any (ctorIndex env)
    | _ => ctorIndex env ci
  if generated then none
  else if (Compiler.implementedByAttr.getParam? env ci.name).isSome then some "implemented_by"
  else if isExtern env ci.name then some "extern"
  else if ci.isUnsafe then some "unsafe"
  else none

/-- Every axiom reachable from the constants still to visit, through a constant's type and value,
an axiom's type and an inductive's constructors, the edges `collectAxioms` follows. -/
partial def reachableAxioms (env : Environment) :
    List Name → NameSet → NameSet → NameSet
  | [], _, axioms => axioms
  | c :: rest, visited, axioms =>
    if visited.contains c then
      reachableAxioms env rest visited axioms
    else
      let visited := visited.insert c
      let uses (e : Expr) : List Name := e.getUsedConstants.toList
      match env.checked.get.find? c with
      | some (.axiomInfo v) => reachableAxioms env (uses v.type ++ rest) visited (axioms.insert c)
      | some (.defnInfo v) =>
        reachableAxioms env (uses v.type ++ uses v.value ++ rest) visited axioms
      | some (.thmInfo v) =>
        reachableAxioms env (uses v.type ++ uses v.value ++ rest) visited axioms
      | some (.opaqueInfo v) =>
        reachableAxioms env (uses v.type ++ uses v.value ++ rest) visited axioms
      | some (.ctorInfo v) => reachableAxioms env (uses v.type ++ rest) visited axioms
      | some (.recInfo v) => reachableAxioms env (uses v.type ++ rest) visited axioms
      | some (.inductInfo v) => reachableAxioms env (uses v.type ++ v.ctors ++ rest) visited axioms
      | some (.quotInfo _) | none => reachableAxioms env rest visited axioms

def main (args : List String) : IO UInt32 := do
  let usage := "usage: axioms.sh DIR:ROOT..."
  let projectPath :: rootArgs := args
    | IO.eprintln usage
      return 2
  if rootArgs.isEmpty then
    IO.eprintln usage
    return 2
  let roots ← rootArgs.mapM fun arg => IO.ofExcept (Root.parse arg)
  let sources ← roots.mapM Root.sources
  let builtin ← getBuiltinSearchPath (← findSysroot)
  searchPathRef.set builtin
  let expected ← standardAxioms
  searchPathRef.set (SearchPath.parse projectPath ++ builtin)
  let rootNames := roots.map (·.module)
  let env ← importModules (rootNames.toArray.map fun module => { module }) {}
  let mut failed := 0
  for (root, modules) in roots.zip sources do
    for module in modules do
      unless env.header.moduleNames.contains module do
        IO.eprintln s!"error: '{module}' sits under '{root.module}', which does not import it"
        failed := failed + 1
  let ours : Name → Bool := fun name =>
    match env.getModuleIdxFor? name with
    | some idx => rootNames.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
    | none => false
  let names := env.constants.fold (fun acc name _ => if ours name then acc.push name else acc) #[]
  if names.isEmpty then
    IO.eprintln s!"error: no declaration found under {rootNames}"
    return 1
  let escapes := env.constants.fold (init := #[]) fun acc name ci =>
    match env.getModuleIdxFor? name with
    | some idx =>
      if compiled.contains env.header.moduleNames[idx.toNat]!.getRoot then
        match compilerEscape env ci with
        | some kind => acc.push (name, kind)
        | none => acc
      else acc
    | none => acc
  for (name, kind) in escapes do
    IO.eprintln s!"error: '{name}' compiles to code the kernel does not check ({kind})"
    failed := failed + 1
  let reached := reachableAxioms (env.setExporting false) names.toList {} {}
  let stray := reached.toList.filter (foreign env expected)
  unless stray.isEmpty do
    let before := failed
    for name in names do
      let bad := violations env expected name
      unless bad.isEmpty do
        IO.eprintln s!"error: '{name}' depends on {bad}"
        failed := failed + 1
    if failed == before then
      IO.eprintln s!"error: the declarations reach {stray}"
      failed := failed + 1
  let modules := sources.foldl (· + ·.size) 0
  if failed == 0 then
    let scope := s!"{names.size} declarations in {modules} modules under {rootNames}"
    IO.println s!"axioms: {scope} rest on {allowed} alone"
    return 0
  else
    IO.eprintln s!"axioms: {failed} failures among {names.size} declarations in {modules} modules"
    return 1
