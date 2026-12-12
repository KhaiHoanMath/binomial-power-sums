import BoundaryStrata.LogarithmicComplex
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
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.component_cover,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.smooth_proper_stratum,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.log_quasiIso,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.log_stabilizes,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.residueIso,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.residueHyperIso,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.faceLogHyperIso,
      ``BinomialPowerSums.DivisorialLog.RingComplex.open_property,
      ``BinomialPowerSums.DivisorialLog.simultaneous_residue_horizontal,
      ``BinomialPowerSums.DivisorialLog.log_property,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.log_mem,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.face_property,
      ``BinomialPowerSums.HarmonicPeriods.HasGeometricOrigin.at_zero,
      ``BinomialPowerSums.HarmonicPeriods.HasGeometricOrigin.operatorQuotient,
      ``BinomialPowerSums.HarmonicPeriods.ordinary_minimal_geometric_origin,
      ``BinomialPowerSums.HarmonicPeriods.alternating_minimal_geometric_origin,
      ``BinomialPowerSums.PeriodSubquotient.geometricConnection_iff,
      ``BinomialPowerSums.HarmonicPeriods.HasGeometricOrigin.minimal_operator,
      ``BinomialPowerSums.HarmonicPeriods.ordinary_grade_order_origin,
      ``BinomialPowerSums.HarmonicPeriods.alternating_grade_order_origin,
      ``BinomialPowerSums.BoundaryResolution.stratumMap_directImage_unit,
      ``BinomialPowerSums.BoundaryResolution.stratumMap_universal_directImage_unit,
      ``BinomialPowerSums.BoundaryResolution.regularDirectImageUniversalIso,
      ``BinomialPowerSums.BoundaryResolution.regularDirectImage_horizontal,
      ``BinomialPowerSums.BoundaryResolution.puncturedComparison,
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
