import BinomialPowerSums.QuarticFifthRelativeTranslations
import BinomialPowerSums.FifthFullGalois
import BinomialPowerSums.SymplecticTransvectionGeneration

/-!
# Full fifth symplectic action while fixing the quartic solution field

The actual relative image is stable under conjugation by the full fifth
group and contains its complete conifold transvection subgroup. Full
nonzero vector orbits carry this axis to every other axis. Elementary
symplectic transvection generation then supplies every fifth automorphism
with a joint lift fixing the complete homogeneous quartic solution field.
-/

namespace BinomialPowerSums.QuarticFifthRelative

open RelativePeriodAlgebra FifthComplex FifthConifoldCoordinates FifthTransvectionOrbit
  SymplecticTransvectionClosure
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] QuarticFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
set_option backward.isDefEq.respectTransparency false

/-- A conjugation-stable subgroup of the actual fifth Galois group is
the full group as soon as it contains all complex conifold translations.
This reusable form isolates the group argument from the other differential
factor in a concrete compositum. -/
theorem fifth_subgroup_eq_top_of_conifold_translations
    (H : Subgroup FifthSolutionField.Automorphism)
    (hconj : ∀ σ ρ : FifthSolutionField.Automorphism, ρ ∈ H → σ*ρ*σ⁻¹ ∈ H)
    (ht : ∀ t : ℂ, FifthConifoldTranslations.conifoldTranslation t ∈ H) : H = ⊤ := by
  let G : Subgroup (Vector ≃ₗ[ℂ] Vector) := H.map actionHom
  have hGconj (σ : FifthSolutionField.Automorphism)
      {e : Vector ≃ₗ[ℂ] Vector} (he : e ∈ G) :
      actionHom σ * e * (actionHom σ)⁻¹ ∈ G := by
    obtain ⟨ρ,hρ,rfl⟩ := he
    refine ⟨σ*ρ*σ⁻¹,hconj σ ρ hρ,?_⟩
    rw [map_mul,map_mul,map_inv]
  have haxis : Axis symplecticForm
      FifthSymplectic.Solutions.complexGram_alternating G vanishingVector := by
    intro t
    refine ⟨FifthConifoldTranslations.conifoldTranslation (t/transvectionScale),ht _,?_⟩
    apply LinearEquiv.ext
    intro x
    change (FifthSolutionField.actionMatrix
      (FifthConifoldTranslations.conifoldTranslation (t/transvectionScale))).mulVec x = _
    rw [actionMatrix_transvection,div_mul_cancel₀ t transvectionScale_ne_zero]
  have hall (v : Vector) : Axis symplecticForm
      FifthSymplectic.Solutions.complexGram_alternating G v := by
    by_cases hv : v = 0
    · rw [hv]
      exact zero_axis _ _ _
    obtain ⟨σ,hσ⟩ := full_nonzero_orbit_of_irreducible
      FifthSolutionField.representation_irreducible vanishingVector v vanishingVector_ne_zero hv
    have he : actionEquiv σ vanishingVector = v := hσ
    intro t
    rw [← he,← conjugate_transvection symplecticForm
      FifthSymplectic.Solutions.complexGram_alternating (actionEquiv σ)
        (actionMatrix_preserves σ)]
    exact hGconj σ (haxis t)
  apply top_unique
  intro σ _
  have hm := SymplecticTransvectionGeneration.isometry_mem symplecticForm
    FifthSymplectic.Solutions.complexGram_alternating
    FifthSymplectic.Solutions.complexGram_nondegenerate G hall
    (actionEquiv σ) (actionMatrix_preserves σ)
  obtain ⟨ρ,hρ,he⟩ := hm
  have heq : ρ = σ := actionHom_injective he
  simpa only [heq] using hρ

/-- The actual relative fifth representation, with no closure enlargement. -/
def relativeImage : Subgroup (Vector ≃ₗ[ℂ] Vector) := supported.map actionHom

theorem relativeImage_conjugate (σ : FifthSolutionField.Automorphism)
    {e : Vector ≃ₗ[ℂ] Vector} (he : e ∈ relativeImage) :
    actionHom σ * e * (actionHom σ)⁻¹ ∈ relativeImage := by
  obtain ⟨ρ,hρ,rfl⟩ := he
  refine ⟨σ*ρ*σ⁻¹,supported_conjugate σ ρ hρ,?_⟩
  rw [map_mul,map_mul,map_inv]

theorem relative_conifold_axis : Axis symplecticForm
    FifthSymplectic.Solutions.complexGram_alternating relativeImage vanishingVector := by
  intro t
  refine ⟨FifthConifoldTranslations.conifoldTranslation (t/transvectionScale),
    conifoldTranslation_mem_supported _,?_⟩
  apply LinearEquiv.ext
  intro x
  change (FifthSolutionField.actionMatrix
    (FifthConifoldTranslations.conifoldTranslation (t/transvectionScale))).mulVec x = _
  rw [actionMatrix_transvection,div_mul_cancel₀ t transvectionScale_ne_zero]

/-- Every symplectic transvection axis occurs while fixing the quartic factor. -/
theorem relative_all_axes (v : Vector) : Axis symplecticForm
    FifthSymplectic.Solutions.complexGram_alternating relativeImage v := by
  by_cases hv : v = 0
  · rw [hv]
    exact zero_axis _ _ _
  obtain ⟨σ,hσ⟩ := full_nonzero_orbit_of_irreducible
    FifthSolutionField.representation_irreducible vanishingVector v vanishingVector_ne_zero hv
  have he : actionEquiv σ vanishingVector = v := hσ
  intro t
  rw [← he,← conjugate_transvection symplecticForm
    FifthSymplectic.Solutions.complexGram_alternating (actionEquiv σ)
      (actionMatrix_preserves σ)]
  exact relativeImage_conjugate σ (relative_conifold_axis t)

/-- The relative image is the whole actual fifth differential Galois group. -/
theorem every_fifth_supported (σ : FifthSolutionField.Automorphism) : σ ∈ supported := by
  rw [fifth_subgroup_eq_top_of_conifold_translations supported
    supported_conjugate conifoldTranslation_mem_supported]
  exact Subgroup.mem_top σ

theorem supported_eq_top : supported = ⊤ := by
  apply top_unique
  intro σ _
  exact every_fifth_supported σ

/-- Every fifth automorphism has an actual joint differential lift fixing
the entire homogeneous quartic solution field pointwise. -/
theorem exists_supported_fifth_extension (σ : FifthSolutionField.Automorphism) :
    ∃ τ : Extension ≃ₐ[FifthComplex.K] Extension,
      IsDifferential τ ∧
      (∀ x ∈ quarticField, τ x = x) ∧ Intertwines τ σ := by
  obtain ⟨τ,hτ,hq,he⟩ := every_fifth_supported σ
  exact ⟨τ,hτ,fun x hx => fixesQuartic_field hq x hx,he⟩

/-- Every isometry of the certified rank-four alternating form is
realized by a joint differential automorphism fixing the quartic field. -/
theorem full_relative_symplectic_image (e : Vector ≃ₗ[ℂ] Vector)
    (he : ∀ x y, symplecticForm (e x) (e y) = symplecticForm x y) :
    ∃ (σ : FifthSolutionField.Automorphism) (τ : Extension ≃ₐ[FifthComplex.K] Extension),
      (∀ i j, FifthSolutionField.actionMatrix σ i j = e (Pi.single j 1) i) ∧
      IsDifferential τ ∧ (∀ x ∈ quarticField, τ x = x) ∧ Intertwines τ σ := by
  obtain ⟨σ,hσ⟩ := FifthSolutionField.fullSymplecticImage e he
  obtain ⟨τ,hτ,hq,heτ⟩ := exists_supported_fifth_extension σ
  exact ⟨σ,τ,hσ,hτ,hq,heτ⟩

end
end BinomialPowerSums.QuarticFifthRelative
