import BoundaryStrata.LogarithmicComplex
import BoundaryStrata.DirectImage
import BoundaryStrata.EtaleChartApplication
import BoundaryStrata.PeriodReduction
import BoundaryStrata.EtaleCoframe
import BoundaryStrata.MiddleDegree
import Lean.Util.CollectAxioms

/-! # Boundary resolution and Theorem 1.3.1

Check the named geometric comparisons and their dependencies, then inspect
every serialized declaration in the companion library. The examples at the
end enforce the exponent range and recurrence hypotheses in the paper.
-/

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
      ``BinomialPowerSums.HarmonicPeriods.alternating_minimal_resolved_period_reduction,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.simple_face_constituent,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.simple_face_proper_degree_le,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.simple_face_in_ambient_of_minimal,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.simple_face_zero_in_ambient,
      ``BinomialPowerSums.BoundaryResolution.face_simple_proper_degree_le] do
    let axioms ← Lean.collectAxioms n
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
    unless env.contains n do throwError "Missing declaration {n}"
    logInfo m!"Checked {n} with axioms {axioms}"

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
    if (Name.isPrefixOf `BoundaryStrata mod.module) || (Name.isPrefixOf `BoundaryResolution mod.module) then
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
  logInfo m!"Audited {entries} serialized entries in {modules} geometry modules ({names.size} distinct declaration names)."


namespace BinomialPowerSums.HarmonicPeriods
open Filter FactorCriterion
example {r d : ℕ} (hr : 2 ≤ r)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary r n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary r n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) (hn : ¬ ∀ᶠ n in atTop, u n = 0) :
    GradeOrderOrigin (fun n => (ordinary r n : ℝ)) u := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact ordinary_grade_order_origin Q hl hm hf u hu hn

example {r d : ℕ} (hr : 2 ≤ r)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating r n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating r n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) (hn : ¬ ∀ᶠ n in atTop, u n = 0) :
    GradeOrderOrigin (fun n => (alternating r n : ℝ)) u := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r-2, by omega⟩
  exact alternating_grade_order_origin Q hl hm hf u hu hn

end BinomialPowerSums.HarmonicPeriods
