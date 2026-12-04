import BinomialPowerSums
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Reject any nonstandard axiom in any declaration exported by a project module. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut declarations : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if `BinomialPowerSums |>.isPrefixOf mod.module then
      modules := modules + 1
      for decl in data.constNames do
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} uses {ax}, which is outside the project's axiom allowlist"
        declarations := declarations + 1
  if declarations == 0 then throwError "No project declarations found"
  logInfo m!"Audited {declarations} declarations in {modules} project modules."
