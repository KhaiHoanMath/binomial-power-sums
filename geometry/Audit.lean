import BoundaryStrata.SeedSharpEuler
import BoundaryStrata.SeedSharpProjective
import BoundaryStrata.ProjectiveDescent
import BoundaryStrata.QuarticProjectiveDegree
import BoundaryStrata.SeedProjectiveFiltration
import BoundaryStrata.ProjectiveCone
import BoundaryStrata.TorusProjectiveDegree
import BoundaryStrata.ProjectiveEmbedding
import BoundaryStrata.ProjectiveModification
import BoundaryStrata.ProjectiveSpaceBundle
import BoundaryStrata.StratumRelativeDimension
import BoundaryStrata.TorusProjectiveModification
import BoundaryStrata.TorusProperDegree
import BoundaryStrata.FifthTorusMiddle
import BoundaryStrata.TorusAmbientCohomology
import BoundaryStrata.TorusSeedResidue
import BoundaryStrata.SmoothCartier
import BoundaryStrata.TorusPolarDivisor
import BoundaryStrata.TorusPolarResidue
import BoundaryStrata.TorusRelativeDimension
import BoundaryStrata.GenericFiberSmooth
import BoundaryStrata.TorusHypersurfaceSmooth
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
  for n in [``BinomialPowerSums.TorusProjectiveDegree.seed_exact_curvature,
      ``BinomialPowerSums.Katz.smooth_simple_nilpotence,
      ``BinomialPowerSums.TorusProjectiveDegree.ordinary_middle,
      ``BinomialPowerSums.TorusProjectiveDegree.alternating_middle,
      ``BinomialPowerSums.TorusProjectiveDegree.ordinary_sharp_on_resolution,
      ``BinomialPowerSums.TorusProjectiveDegree.alternating_sharp_on_resolution,
      ``BinomialPowerSums.TorusProjectiveDegree.seed_least_degrees,
      ``BinomialPowerSums.KatzProjective.curvature,
      ``BinomialPowerSums.AffineComparison.projective_curvature_below,
      ``BinomialPowerSums.AffineComparison.projectivizes_charts,
      ``BinomialPowerSums.AffineComparison.projective_descent,
      ``BinomialPowerSums.AffineComparison.least_smooth_iff_projective,
      ``BinomialPowerSums.AffineComparison.seed_sharp_of_projective_curvature,
      ``BinomialPowerSums.AffineComparison.seed_sharp_of_projective_cochains,
      ``BinomialPowerSums.BoundaryResolution.exists_resolution,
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
      ``BinomialPowerSums.BoundaryResolution.face_simple_proper_degree_le,
      ``BinomialPowerSums.GenericFiber.smooth_generic_fiber,
      ``BinomialPowerSums.GenericHypersurface.coordinateRing_smooth,
      ``BinomialPowerSums.TorusHypersurface.ordinary_smooth,
      ``BinomialPowerSums.TorusHypersurface.alternating_smooth,
      ``BinomialPowerSums.TorusHypersurface.both_smooth_integral,
      ``BinomialPowerSums.TorusHypersurface.both_polar_adapted,
      ``BinomialPowerSums.TorusHypersurface.polar_component_eq,
      ``BinomialPowerSums.TorusHypersurface.polar_stratum_eq,
      ``BinomialPowerSums.TorusHypersurface.polar_only_first_weight,
      ``BinomialPowerSums.TorusHypersurface.firstResidueIso,
      ``BinomialPowerSums.TorusHypersurface.firstResidue_horizontal,
      ``BinomialPowerSums.TorusHypersurface.polar_simple_constituent,
      ``BinomialPowerSums.TorusHypersurface.ordinary_relative_dimension,
      ``BinomialPowerSums.TorusHypersurface.alternating_relative_dimension,
      ``BinomialPowerSums.TorusHypersurface.ordinary_closed_stalk_dimension,
      ``BinomialPowerSums.TorusHypersurface.alternating_closed_stalk_dimension,
      ``BinomialPowerSums.TorusSeedResidue.polarComplement_eq_basicOpen,
      ``BinomialPowerSums.TorusSeedResidue.chart_range,
      ``BinomialPowerSums.TorusSeedResidue.chart_over,
      ``BinomialPowerSums.TorusSeedResidue.ordinary_log_reduction,
      ``BinomialPowerSums.TorusSeedResidue.alternating_log_reduction,
      ``BinomialPowerSums.TorusSeedResidue.ordinary_seed_residue,
      ``BinomialPowerSums.TorusSeedResidue.alternating_seed_residue,
      ``BinomialPowerSums.TorusAmbientCohomology.ambient_top_mem,
      ``BinomialPowerSums.TorusAmbientCohomology.simple_constituent_scalar,
      ``BinomialPowerSums.TorusAmbientCohomology.not_scalar_of_finrank,
      ``BinomialPowerSums.TorusAmbientCohomology.ordinary_seed_hypersurface,
      ``BinomialPowerSums.TorusAmbientCohomology.alternating_seed_hypersurface,
      ``BinomialPowerSums.FifthTorusMiddle.fifth_seed_hypersurface,
      ``BinomialPowerSums.BoundaryResolution.smooth_affine_compactification,
      ``BinomialPowerSums.BoundaryResolution.AffineCompactification.relative_dimension,
      ``BinomialPowerSums.TorusProperDegree.ordinary_seed_proper_degree_le,
      ``BinomialPowerSums.TorusProperDegree.alternating_seed_proper_degree_le,
      ``BinomialPowerSums.TorusProperDegree.fifth_seed_proper_degree_le_three,
      ``BinomialPowerSums.TorusProperDegree.fifth_seed_proper_degree_one_to_three,
      ``BinomialPowerSums.ProjectiveEmbedding.projective_affine_embedding,
      ``BinomialPowerSums.ProjectiveEmbedding.projective_affine_iff,
      ``BinomialPowerSums.ProjectiveEmbedding.projective_closed_comp,
      ``BinomialPowerSums.BoundaryResolution.ClosureResolution.closureMap_projective,
      ``BinomialPowerSums.BoundaryResolution.ClosureResolution.modification_projective,
      ``BinomialPowerSums.BoundaryResolution.ClosureResolution.resolved_dimension,
      ``BinomialPowerSums.BoundaryResolution.snc_stratum_stalk_dimension,
      ``BinomialPowerSums.BoundaryResolution.snc_stratum_relative_dimension,
      ``BinomialPowerSums.BoundaryResolution.ResolvedOpen.stratum_relative_dimension,
      ``BinomialPowerSums.TorusHypersurface.ordinary_modification_projective,
      ``BinomialPowerSums.TorusHypersurface.alternating_modification_projective,
      ``BinomialPowerSums.TorusProjectiveModification.fifth_seed_projective_modification_degree_one_to_three,
      ``BinomialPowerSums.ProjectiveCone.projective_blowup_sequence,
      ``BinomialPowerSums.BoundaryResolution.ClosureResolution.resolved_projective,
      ``BinomialPowerSums.BoundaryResolution.ClosureResolution.resolved_projective_embedding,
      ``BinomialPowerSums.BoundaryResolution.ClosureResolution.simple_affine_middle_projective_degree_le,
      ``BinomialPowerSums.TorusProjectiveDegree.ordinary_simple_projective_degree_le,
      ``BinomialPowerSums.TorusProjectiveDegree.alternating_simple_projective_degree_le,
      ``BinomialPowerSums.TorusProjectiveDegree.fifth_middle_projective_degree_one_to_three,
      ``BinomialPowerSums.TorusProjectiveDegree.fifth_projective_degree_one_to_three,
      ``BinomialPowerSums.PeriodSubquotient.Connection.simple_constituent_filtration,
      ``BinomialPowerSums.PeriodSubquotient.boundedProjectiveConnection_iff_simple_constituents,
      ``BinomialPowerSums.PeriodSubquotient.boundedProjectiveConnection_serreClosed,
      ``BinomialPowerSums.TorusProjectiveDegree.ordinary_simple_projective_middle_bound,
      ``BinomialPowerSums.TorusProjectiveDegree.alternating_simple_projective_middle_bound,
      ``BinomialPowerSums.TorusProjectiveDegree.ordinary_seed_projective,
      ``BinomialPowerSums.TorusProjectiveDegree.alternating_seed_projective,
      ``BinomialPowerSums.TorusProjectiveDegree.seed_minimal_operator_projective,
      ``BinomialPowerSums.TorusProjectiveDegree.seed_minimal_operator_positive_middle,
      ``BinomialPowerSums.TorusProjectiveDegree.seed_sharp_of_residue_bound,
      ``BinomialPowerSums.TorusProjectiveDegree.seed_sharp_small,
      ``BinomialPowerSums.TorusProjectiveDegree.ordinary_minimal_affine,
      ``BinomialPowerSums.TorusProjectiveDegree.alternating_minimal_affine,
      ``BinomialPowerSums.TorusProjectiveDegree.ordinary_minimal_on_resolution,
      ``BinomialPowerSums.TorusProjectiveDegree.alternating_minimal_on_resolution,
      ``BinomialPowerSums.TorusProjectiveDegree.ordinary_seed_projective_filtration,
      ``BinomialPowerSums.TorusProjectiveDegree.alternating_seed_projective_filtration,
      ``BinomialPowerSums.TorusProjectiveDegree.seed_minimal_operator_projective_filtration] do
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

/-! Kernel replay of the new generic hypersurface comparisons. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let opts ← getOptions
  let targets := #[`BoundaryStrata.GenericFiberSmooth,
    `BoundaryStrata.TorusHypersurfaceSmooth,
    `BoundaryStrata.SmoothCartier,
    `BoundaryStrata.TorusPolarDivisor,
    `BoundaryStrata.TorusPolarResidue,
    `BoundaryStrata.TorusRelativeDimension,
    `BoundaryStrata.TorusSeedResidue,
    `BoundaryStrata.TorusAmbientCohomology,
    `BoundaryStrata.FifthTorusMiddle,
    `BoundaryStrata.SmoothAffineCompactification,
    `BoundaryStrata.SmoothAffineComparison,
    `BoundaryStrata.TorusProperDegree,
    `BoundaryStrata.ProjectiveEmbedding,
    `BoundaryStrata.ProjectiveModification,
    `BoundaryStrata.ProjectiveSpaceBundle,
    `BoundaryStrata.StratumRelativeDimension,
    `BoundaryStrata.TorusProjectiveModification,
    `BoundaryStrata.ProjectiveCone,
    `BoundaryStrata.TorusProjectiveDegree, `BoundaryStrata.QuarticProjectiveDegree,
    `BoundaryStrata.SeedProjectiveFiltration,
    `BoundaryStrata.ProjectiveDescent,
    `BoundaryStrata.SeedSharpProjective,
    `BoundaryStrata.SeedSharpEuler]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut found : NameSet := {}
  let mut names : NameSet := {}
  let mut checked : NameSet := {}
  let mut entries : Nat := 0
  let mut bodies : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if targets.contains mod.module then
      found := found.insert mod.module
      for decl in data.constants do
        if decl.isAxiom || decl.isUnsafe || decl.isPartial then
          throwError "{mod.module}: forbidden declaration {decl.name}"
        match Kernel.check env {} decl.type with
        | .error ex =>
          throwError "{mod.module}: type of {decl.name} failed kernel checking:\n{ex.toMessageData opts}"
        | .ok sort =>
          match Kernel.whnf env {} sort with
          | .ok (.sort _) => pure ()
          | .ok _ => throwError "{mod.module}: declared type of {decl.name} is not a type"
          | .error ex =>
            throwError "{mod.module}: sort of {decl.name} failed kernel checking:\n{ex.toMessageData opts}"
        if let some body := decl.value? true then
          let inferred ← match Kernel.check env {} body with
            | .ok inferred => pure inferred
            | .error ex =>
              throwError "{mod.module}: body of {decl.name} failed kernel checking:\n{ex.toMessageData opts}"
          match Kernel.isDefEq env {} inferred decl.type with
          | .ok true => pure ()
          | .ok false =>
            throwError "{mod.module}: body of {decl.name} does not have its declared type"
          | .error ex =>
            throwError "{mod.module}: type comparison for {decl.name} failed:\n{ex.toMessageData opts}"
          bodies := bodies + 1
        for dep in decl.getUsedConstantsAsSet.insert decl.name do
          unless checked.contains dep do
            match env.checked.get.find? dep with
            | none => throwError "{mod.module}: {decl.name} refers to unavailable declaration {dep}"
            | some info =>
              if info.isUnsafe || info.isPartial then
                throwError "{mod.module}: {decl.name} refers to unsafe or partial declaration {dep}"
            for ax in ← collectAxioms dep do
              unless allowed.contains ax do
                throwError "{mod.module}: {decl.name} depends on {ax} through {dep}"
            checked := checked.insert dep
        names := names.insert decl.name
        entries := entries + 1
  for target in targets do
    unless found.contains target do
      throwError "Required geometry module was not imported: {target}"
  if entries == 0 then throwError "No new geometry declarations found"
  logInfo m!"Kernel-checked {entries} serialized declaration types and {bodies} bodies in {found.size} new geometry modules ({names.size} distinct names); axiom dependencies are restricted to propext, Classical.choice, Quot.sound."

#check BinomialPowerSums.QuarticProjectiveDegree.quartic_middle_projective_degree_one_to_two
#check BinomialPowerSums.QuarticProjectiveDegree.quartic_projective_degree_one_to_two
