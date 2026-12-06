import BoundaryStrata.LogarithmicComplex
import BoundaryStrata.ResolvedLogComparison
import BoundaryStrata.DirectImage
import BoundaryStrata.EtaleChartApplication
import BoundaryStrata.PeriodReduction
import BoundaryStrata.EtaleCoframe
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for n in [``BinomialPowerSums.BoundaryResolution.exists_resolution,
      ``BinomialPowerSums.BoundaryResolution.face_resolution,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.openIso,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.strata,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.logWeight_compare,
      ``BinomialPowerSums.BoundaryResolution.stratumMap_over, ``BinomialPowerSums.BoundaryResolution.stratumMap_affine,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.exactChart,
      ``BinomialPowerSums.BoundaryResolution.stratumMap_directImage_unit,
      ``BinomialPowerSums.BoundaryResolution.stratumMap_universal_directImage_unit,
      ``BinomialPowerSums.BoundaryResolution.regularDirectImageUniversalIso,
      ``BinomialPowerSums.BoundaryResolution.regularDirectImage_horizontal,
      ``BinomialPowerSums.BoundaryResolution.puncturedComparison,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.logarithmicComparison,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.logarithmicComparison_openDeRham,
      ``BinomialPowerSums.BoundaryResolution.faceModel_openIso_stratumMap,
      ``BinomialPowerSums.BoundaryResolution.faceModel_logarithmicComparison,
      ``BinomialPowerSums.HarmonicPeriods.ordinary_minimal_local_chart_comparison,
      ``BinomialPowerSums.HarmonicPeriods.alternating_minimal_local_chart_comparison,
      ``BinomialPowerSums.HarmonicPeriods.ordinary_minimal_resolved_period_reduction,
      ``BinomialPowerSums.HarmonicPeriods.alternating_minimal_resolved_period_reduction] do
    let axioms ← Lean.collectAxioms n
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
    unless env.contains n do throwError "Missing declaration {n}"
    logInfo m!"Checked {n} with axioms {axioms}"
