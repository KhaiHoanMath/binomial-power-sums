import BoundaryStrata.PeriodCohomology
import BoundaryStrata.EtaleCoframe
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for n in [``BinomialPowerSums.BoundaryResolution.exists_resolution,
      ``BinomialPowerSums.BoundaryResolution.face_resolution,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.openIso,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.strata,
      ``BinomialPowerSums.BoundaryResolution.stratumMap_over, ``BinomialPowerSums.BoundaryResolution.stratumMap_affine,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.exactChart,
      ``BinomialPowerSums.BoundaryResolution.puncturedComparison] do
    let axioms ← Lean.collectAxioms n
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
    unless env.contains n do throwError "Missing declaration {n}"
    logInfo m!"Checked {n} with axioms {axioms}"
