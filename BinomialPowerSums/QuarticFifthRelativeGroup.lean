import BinomialPowerSums.FifthFullGalois
import BinomialPowerSums.SymplecticTransvectionGeneration

/-!
# Conifold translations generate a normal relative fifth image

A subgroup of the actual fifth differential Galois group which is stable
under conjugation and contains the full complex conifold flow contains
every symplectic transvection and therefore the whole actual fifth group.
-/

namespace BinomialPowerSums.QuarticFifthRelative

open RelativePeriodAlgebra FifthComplex FifthConifoldCoordinates FifthTransvectionOrbit
  SymplecticTransvectionClosure
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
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
  simpa only [heq, SetLike.mem_coe] using hρ

end
end BinomialPowerSums.QuarticFifthRelative
