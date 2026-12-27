module

import Lean
import Lake.Check.Compare
import all Lake.Check.Axioms

/-!
Adapted from the companion repository quantum-bkt-lean (scripts/Interface.lean)
for the Ohmic pairing formalization.
This audit also rejects differences in the exposed auxiliary definitions.

# Preflight of the public interfaces using the Lake comparison functions

This developer diagnostic uses the constant maps of the two independently
built modules before serialization. It must only read local builds whose
origin is known. The official comparison reads untrusted exports
and rechecks proofs with the kernels. This file is never imported by a proof.
-/

open Lean

private structure Targets where
  challenge_module : String
  solution_module : String
  theorem_names : Array String
  permitted_axioms : Array String
  definition_names : Option (Array String) := none
  deriving FromJson

/-- Kernel constants requested by the v4.36.0 comparison driver. -/
private def primitives : Array Name :=
  #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor,
    ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat,
    ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
    ``optParam, ``autoParam, ``semiOutParam, ``outParam]

/-- Fork from the same immutable Mathlib input. Each side loads its own project
modules and gets a separate full environment, including all proof bodies. -/
private def declarations (base : ImportState) (n : String) :
    IO (LeanExport.ExportedEnv × Array Name × Array Name) := do
  let imports : Array Import := #[{module := n.toName}]
  let (_, state) ← (importModulesCore imports).run base
  let env ← finalizeImport state imports {} (leakEnv := false) (loadExts := false)
  let mut modules := #[]
  let mut locals := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Ohmic).isPrefixOf mod || mod == `Solution || mod == `Challenge || (`QXY).isPrefixOf mod then
      unless data.isModule do throw (IO.userError s!"Missing module header in {mod}")
      modules := modules.push mod
      locals := locals ++ data.constNames
  return ({ constMap := env.constants.map₁, constOrder := #[] }, modules, locals)

/-- Start the same Lake traversal at *every* local kernel declaration, including
private lemmas, generated auxiliaries, constructors and recursors. -/
private def auditAll (label : String) (env : LeanExport.ExportedEnv) (locals allowed : Array Name) : IO Unit := do
  let mut proofs := 0
  let mut models := 0
  let generated : Array Name := #[]
  let mut recursion := #[]
  let mut roots := #[]
  for n in locals do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing declaration {n}")
    if ci.isPartial then
      -- Compiling a recursive definition creates a separate implementation.
      -- Its source constant must have a total kernel definition.
      let .str parent "_unsafe_rec" := n | throw (IO.userError s!"Unexpected recursion {n}")
      let some (.defnInfo defn) := env.constMap[parent]?
        | throw (IO.userError s!"Missing kernel definition {parent}")
      unless defn.safety == .safe do throw (IO.userError s!"Non-total parent {parent}")
      recursion := recursion.push n
    if !ci.isPartial && !ci.isUnsafe then roots := roots.push n
    if ci.isUnsafe then
      throw (IO.userError s!"Unexpected implementation {n}")
    match ci with
    | .thmInfo _ => proofs := proofs + 1
    | .defnInfo _ => models := models + 1
    | .axiomInfo _ | .quotInfo _ => throw (IO.userError s!"Unexpected primitive {n}")
    | _ => pure ()
  IO.println s!"{label} implementation details for {recursion.size} recursive definitions and {generated.size} enumeration types."
  if label == "Solution" && proofs == 0 then throw (IO.userError "No project proofs found")
  let ctx : Lake.Check.Axioms.Context := { solution := env, legalAxioms := Std.HashSet.ofArray allowed }
  let (_, checked) ← IO.ofExcept <|
    (Lake.Check.Axioms.loop.run ctx).run { worklist := roots, checked := {} }
  for n in checked.checked do
    let some ci := env.constMap[n]? | throw (IO.userError s!"Missing dependency {n}")
    if ci.isPartial || ci.isUnsafe then
      throw (IO.userError s!"Implementation dependency of a logical declaration {n}")
  -- The logical closure excludes executable implementations. Traverse them too
  -- to check dependencies without allowing them to justify any theorem.
  IO.ofExcept <| (Lake.Check.Axioms.loop.run ctx).run'
    { checked with worklist := recursion ++ generated }
  IO.println s!"{label} checked all {locals.size} kernel declarations, including {proofs} theorems and {models} definitions."

private def dif (a b : Expr) : String := Id.run do
  let ca := a.getUsedConstants
  let cb := b.getUsedConstants
  return s!"challenge only {ca.filter fun x => !cb.contains x}, solution only {cb.filter fun x => !ca.contains x}"

private def simpleHole : Expr → Bool
  | .lam _ _ body _ | .mdata _ body => simpleHole body
  | e => e.isSorry && !e.isSyntheticSorry

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [path, inventory] := args | throw (IO.userError "Expected config and module inventory")
  let obj ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cfg : Targets ← IO.ofExcept (fromJson? obj)
  let names := cfg.theorem_names.map String.toName
  let permitted := cfg.permitted_axioms.map String.toName
  let defs := (cfg.definition_names.getD #[]).map String.toName
  let (challenge, solution) ← withImporting do
    let (_, base) ← (importModulesCore #[{module := `Mathlib}]).run
    let challenge ← declarations base cfg.challenge_module
    let solution ← declarations base cfg.solution_module
    pure (challenge, solution)
  let (challenge, challengeMods, challengeLocals) := challenge
  let (solution, solutionMods, locals) := solution
  let expected := (← IO.FS.lines inventory).map String.toName
  unless challengeMods == #[`Challenge] do throw (IO.userError "Challenge imports project code")
  unless solutionMods.qsort Name.quickLt == expected.qsort Name.quickLt do
    throw (IO.userError "Unexpected solution import closure")
  IO.println s!"Checked module inventory for all {expected.size} solution modules."
  for n in challengeLocals do
    let some ca := challenge.constMap[n]? | throw (IO.userError s!"Missing challenge constant {n}")
    -- Private names contain the defining module. Preserve each complete user name,
    -- require a unique private counterpart and check its full type and body below.
    let key ← if let some u := privateToUserName? n then do
        let hits := locals.filter fun p => privateToUserName? p == some u
        if hits.size != 1 then
          let related := locals.filter fun p => (privateToUserName p).getPrefix == u.getPrefix
          throw (IO.userError s!"Expected exactly one counterpart for {n}, found {hits}. Related names {related}.")
        pure hits[0]!
      else pure n
    if let some cb := solution.constMap[key]? then
      if ca.type != cb.type then
        throw (IO.userError s!"Different type {n} {dif ca.type cb.type} {(toString ca.type).take 98} {(toString cb.type).take 98}")
      if let some a := ca.value? then
        if let some b := cb.value? then
          if !ca.isTheorem && a != b then
            throw (IO.userError s!"Different body {n} {dif a b}")
        else throw (IO.userError s!"Missing body {n}")
    else throw (IO.userError s!"Missing name {n}")
  IO.println s!"Matched the types and definition bodies of all {challengeLocals.size} Challenge declarations."
  auditAll "Solution" solution locals permitted
  let goals : Array Name := #[`Ohmic.Results.oscillator,
    `Ohmic.Results.continuum,
    `Ohmic.Results.oscillator_weight,
    `Ohmic.Results.paths_criterion,
    `Ohmic.Results.differential,
    `Ohmic.Results.twisted_trace,
    `Ohmic.Results.all_twists,
    `Ohmic.Results.winding_response,
    `Ohmic.Results.small_repulsion,
    `Ohmic.Results.counterwinding,
    `Ohmic.Results.matched,
    `Ohmic.Results.thermal_binding,
    `Ohmic.Results.boson_core,
    `Ohmic.Results.hamiltonians,
    `Ohmic.Results.signed_spectrum,
    `Ohmic.Results.spectral_bounds,
    `Ohmic.Results.two_particle,
    `Ohmic.Results.pair_contact,
    `Ohmic.Results.square_pairs,
    `Ohmic.Results.laplace_moments,
    `Ohmic.Results.finite_hopping,
    `Ohmic.Results.certificates,
    `Ohmic.Results.canonical,
    `Ohmic.Results.quarter_filling,
    `Ohmic.Results.balanced,
    `Ohmic.Results.closed_canonical,
    `Ohmic.Results.high_temperature,
    `Ohmic.Results.pair_superfluid]
  unless names == goals && defs.isEmpty do throw (IO.userError "Unexpected comparison targets")
  for goal in names do
    let some (.thmInfo question) := challenge.constMap[goal]?
      | throw (IO.userError s!"Missing independent statement {goal}")
    unless simpleHole question.value do
      throw (IO.userError s!"Expected just a statement placeholder for {goal}")
    let some (.thmInfo target) := solution.constMap[goal]?
      | throw (IO.userError s!"Missing proof {goal}")
    unless target.levelParams == question.levelParams && target.type == question.type do
      throw (IO.userError s!"Unexpected goal or additional parameters for {goal}")
    IO.println s!"Exact theorem type checked for {goal}."
  auditAll "Challenge model" challenge (challengeLocals.filter (fun n => !names.contains n)) permitted
  IO.println s!"{names.size} independent statement placeholders, outside the solution."
  IO.println "Local interface diagnostic only. No export or kernel replay."
  IO.ofExcept (Lake.Check.compareAt challenge solution (names ++ permitted) defs primitives)
  IO.ofExcept (Lake.Check.checkAxioms solution names defs permitted)
  IO.println s!"{path} declarations and dependencies match for {names.size} targets"
