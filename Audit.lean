module

import Lean

open Lean

private def checkedAxioms (env : Environment) (declName : Name) (allowed : Array Name) : IO (Array Name) := do
  let used ← Core.CoreM.toIO' (collectAxioms declName)
    { fileName := "Audit.lean", fileMap := default } { env }
  for axiomName in used do
    unless allowed.contains axiomName do
      throw (IO.userError s!"{declName}: unexpected axiom {axiomName}")
  return used

private def readTheorem (env : Environment) (declName : Name) : IO TheoremVal := do
  let some (.thmInfo result) := env.find? declName
    | throw (IO.userError s!"not a theorem: {declName}")
  return result

private partial def visit (env : Environment) (declName : Name) : StateT NameSet IO Unit := do
  if (← get).contains declName then return
  modify (·.insert declName)
  let some info := env.find? declName | throw (IO.userError s!"unknown dependency {declName}")
  if let .axiomInfo _ := info then
    unless #[`propext, `Classical.choice, `Quot.sound].contains declName do
      throw (IO.userError s!"unexpected axiom {declName}")
  for dep in info.getUsedConstantsAsSet do
    visit env dep

private partial def mismatch (left right : Expr) : String :=
  match left, right with
  | .app fn arg, .app fn' arg' => if fn == fn' then mismatch arg arg' else mismatch fn fn'
  | .forallE _ domain body _, .forallE _ domain' body' _
  | .lam _ domain body _, .lam _ domain' body' _ =>
    if domain == domain' then mismatch body body' else mismatch domain domain'
  | _, _ => s!"{left} vs {right}"

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let challenge ← importModules #[{module := `Challenge}] {} (leakEnv := true)
  let solution ← importModules #[{module := `Solution}] {} (leakEnv := true)
  unless !args.isEmpty && (solution.getModuleIdx? `Challenge).isNone &&
      (challenge.getModuleIdx? `Solution).isNone do
    throw (IO.userError "missing targets or cross-import")
  for entry in ← (System.FilePath.mk "Canard").readDir do
    if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throw (IO.userError "invalid filename")
      let moduleName := Name.str `Canard stem
      unless (solution.getModuleIdx? moduleName).isSome && (challenge.getModuleIdx? moduleName).isNone do
        throw (IO.userError s!"wrong import closure for {moduleName}")
  let stdAxioms := #[`propext, `Classical.choice, `Quot.sound]
  let chalThmAxioms := #[`propext, `Classical.choice, `Quot.sound, `sorryAx]
  -- Check every definition declared in Challenge has 0 sorryAx and matches Solution verbatim.
  let some chalIdx := challenge.getModuleIdx? `Challenge | throw (IO.userError "missing Challenge")
  let mut defCount := 0
  for declName in challenge.header.moduleData[chalIdx]!.constNames do
    if let some (.defnInfo spec) := challenge.find? declName then
      let _ ← checkedAxioms challenge declName stdAxioms
      let some (.defnInfo actual) := solution.find? declName
        | throw (IO.userError s!"missing definition in Solution: {declName}")
      unless spec.levelParams == actual.levelParams && spec.type == actual.type && spec.value == actual.value do
        throw (IO.userError s!"{declName}: definition mismatch {mismatch spec.value actual.value}")
      defCount := defCount + 1
  IO.println s!"Challenge definitions: {defCount} checked (0 sorryAx, exact match in Solution)"
  -- Check every named target theorem matches in type and levelParams, with std axioms only in Solution.
  for arg in args do
    let declName := arg.toName
    let spec ← readTheorem challenge declName
    let proof ← readTheorem solution declName
    unless spec.levelParams == proof.levelParams && spec.type == proof.type do
      throw (IO.userError s!"{declName}: statement mismatch {mismatch spec.type proof.type}")
    let specUsed ← checkedAxioms challenge declName chalThmAxioms
    let used ← checkedAxioms solution declName stdAxioms
    IO.println s!"{declName}: equal types; Challenge {specUsed}; Solution {used}"
  -- Walk full Solution closure over Canard.* and Solution.
  let mut count := 0
  let mut seen : NameSet := {}
  for moduleName in solution.header.moduleNames do
    if (`Canard).isPrefixOf moduleName || moduleName == `Solution then
      let some idx := solution.getModuleIdx? moduleName | throw (IO.userError "missing module")
      for declName in solution.header.moduleData[idx]!.constNames do
        if let some (.thmInfo _) := solution.find? declName then
          let (_, updated) ← (visit solution declName).run seen
          seen := updated
          count := count + 1
        if let some (.axiomInfo _) := solution.find? declName then
          throw (IO.userError s!"custom axiom {declName}")
  unless count > 0 do throw (IO.userError "empty inventory")
  IO.println s!"Solution closure: {count} local theorem declarations checked (including generated ones)"
