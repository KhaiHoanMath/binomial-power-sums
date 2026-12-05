import BinomialPowerSums
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Audit every declaration serialized by a project module, including private
declarations and generated theorems outside the project namespace. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : NameSet := {}
  let mut checked : NameSet := {}
  let mut entries : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if `BinomialPowerSums |>.isPrefixOf mod.module then
      modules := modules + 1
      for decl in data.constants do
        if decl.isAxiom then
          throwError "{mod.module} declares the axiom {decl.name}"
        -- Generated theorems can share a name across modules. Inspect the
        -- dependencies of every serialized body before deduplicating lookups.
        for dep in decl.getUsedConstantsAsSet.insert decl.name do
          unless checked.contains dep do
            unless (env.checked.get.find? dep).isSome do
              throwError "{mod.module}: {decl.name} refers to an unavailable declaration {dep}"
            for ax in ← collectAxioms dep do
              unless allowed.contains ax do
                throwError "{mod.module}: {decl.name} depends on {ax} through {dep}"
            checked := checked.insert dep
        names := names.insert decl.name
        entries := entries + 1
  if entries == 0 then throwError "No project declarations found"
  logInfo m!"Audited {entries} serialized entries in {modules} project modules ({names.size} distinct declaration names)."
