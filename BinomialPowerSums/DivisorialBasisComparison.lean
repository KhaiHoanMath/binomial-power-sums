import BinomialPowerSums.BasisQuasiIso
import BinomialPowerSums.DivisorialLogLocalTerms

/-! # From the logarithmic inclusion on a basis to the global comparison

The inclusion used on a basis open is the evaluation of the map of
presheaf complexes before sheafification. Its target already computes
sections of the ordinary direct image on this open. -/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite GeneratedFormSheaf
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X)
set_option backward.isDefEq.respectTransparency false

/-- The presheaf inclusion evaluated on V, with target forms on V ∩ U. -/
abbrev localInclusion (V : Opens X) :=
  (((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} K)).obj (op V)).mapHomologicalComplex
    (ComplexShape.up ℕ)).map (rawInclusion (onComplement p U) (onComplementD p U)
      (allGenerators p U) (onComplementD_squared p U))

section Basis
variable {ι : Type u} (V : ι → Opens X) (hV : Opens.IsBasis (Set.range V))
    (h : ∀ i, QuasiIso (localInclusion p U (V i)))
include hV h

/-- Comparison of presheaf complexes on a basis implies comparison of
the sheafified complexes in every degree. -/
theorem logarithmicInclusion_quasiIso_of_basis : QuasiIso (logarithmicInclusion p U) :=
  BasisSheafification.quasiIso_of_basis V hV (rawInclusion (onComplement p U)
    (onComplementD p U) (allGenerators p U) (onComplementD_squared p U)) h

/-- In particular the comparison targets the ordinary direct image. -/
theorem fullToPunctured_quasiIso_of_basis : QuasiIso (fullToPunctured p U) := by
  have := logarithmicInclusion_quasiIso_of_basis p U V hV h
  unfold fullToPunctured
  infer_instance

end Basis

/-- It suffices to find comparison charts refining every open neighborhood.
The family of all such opens then forms a basis. -/
theorem fullToPunctured_quasiIso_of_nhds
    (h : ∀ (W : Opens X) (x : X), x ∈ W →
      ∃ V : Opens X, x ∈ V ∧ V ≤ W ∧ QuasiIso (localInclusion p U V)) :
    QuasiIso (fullToPunctured p U) := by
  let B := {V : Opens X // QuasiIso (localInclusion p U V)}
  refine fullToPunctured_quasiIso_of_basis p U (fun i : B => i.1) ?_ (fun i => i.2)
  apply Opens.isBasis_iff_nbhd.mpr
  intro W x hx
  obtain ⟨V, hxV, hVW, hv⟩ := h W x hx
  exact ⟨V, ⟨⟨V, hv⟩, rfl⟩, hxV, hVW⟩

end
end BinomialPowerSums.DivisorialLog
