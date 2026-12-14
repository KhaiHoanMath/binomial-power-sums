import BinomialPowerSums.FifthJointConifold
import BinomialPowerSums.FifthRelativeOrbitCriterion

/-!
# The full fifth symplectic image relative to the lower solution field

Every symplectic isometry of the certified fifth solution representation
is realized by a differential automorphism of the actual joint field
which fixes the complete lower solution factor pointwise.
-/

namespace BinomialPowerSums.FifthRelativeFullImage

open FifthComplex FifthSolutionField FifthTransvectionOrbit FifthConifoldCoordinates
open FifthRelativeOrbitCriterion
open scoped Differential RatFunc
noncomputable section
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
attribute [local instance] FifthJointSolutionField.baseAlgebra FifthJointSolutionField.baseTower
attribute [local instance] FifthJointSolutionField.differential
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000
set_option maxHeartbeats 600000

abbrev Joint := FifthJointSolutionField.Joint

private theorem all_lifts (σ : Automorphism) :
    ∃ τ : Joint ≃ₐ[FifthComplex.K] Joint, IsLift σ τ := by
  obtain ⟨τ,hd,hc⟩ := FifthJointSolutionField.lift_fifth_automorphism σ
  exact ⟨τ,⟨hd,hc⟩⟩

/-- Full relative symplectic image, with actual differential lift witnesses. -/
theorem full_symplectic_lifts (e : Vector ≃ₗ[ℂ] Vector)
    (he : ∀ x y, symplecticForm (e x) (e y) = symplecticForm x y) :
    ∃ σ : Automorphism, ∃ τ : Joint ≃ₐ[FifthComplex.K] Joint,
      IsLift σ τ ∧ (∀ x ∈ FifthJointSolutionField.lowerField, τ x = x) ∧
      actionEquiv σ = e := by
  let B := FifthJointSolutionField.lowerField
  let H := (fixedLiftGroup B).map actionHom
  have hconj : ∀ g : Vector ≃ₗ[ℂ] Vector,
      (∀ x y, symplecticForm (g x) (g y) = symplecticForm x y) →
      ∀ h ∈ H, g*h*g⁻¹ ∈ H := by
    intro g hg h hh
    obtain ⟨σ,hσ⟩ := symplecticRepresentation_bijective.2 ⟨g,hg⟩
    have hs : actionHom σ = g := congrArg Subtype.val hσ
    obtain ⟨ρ,hρ,rfl⟩ := hh
    refine ⟨σ*ρ*σ⁻¹,fixedLiftGroup_conjugate B FifthJointSolutionField.lowerField_stable
      all_lifts σ ρ hρ,?_⟩
    simp only [map_mul,map_inv,hs]
  have haxis : SymplecticTransvectionClosure.Axis symplecticForm
      FifthSymplectic.Solutions.complexGram_alternating H vanishingVector := by
    intro t
    let σ := FifthConifoldTranslations.conifoldTranslation (t/transvectionScale)
    obtain ⟨τ,hd,hc,hfix⟩ := FifthJointConifold.conifold_lift (t/transvectionScale)
    refine ⟨σ,⟨τ,⟨hd,hc⟩,hfix⟩,?_⟩
    apply LinearEquiv.ext
    intro x
    change (actionMatrix σ).mulVec x = _
    dsimp only [σ]
    rw [actionMatrix_transvection,div_mul_cancel₀ t transvectionScale_ne_zero]
  have hem := SymplecticNormalTransvections.isometry_mem_of_normal symplecticForm
    FifthSymplectic.Solutions.complexGram_alternating
    FifthSymplectic.Solutions.complexGram_nondegenerate H hconj vanishingVector
    vanishingVector_ne_zero haxis e he
  obtain ⟨σ,⟨τ,hτ,hfix⟩,hσ⟩ := hem
  exact ⟨σ,τ,hτ,hfix,hσ⟩

/-- Every prescribed fifth-field automorphism extends while fixing the
whole lower fundamental field pointwise. -/
theorem lift_fifth_fixing_lower (σ : Automorphism) :
    ∃ τ : Joint ≃ₐ[FifthComplex.K] Joint, IsLift σ τ ∧
      ∀ x ∈ FifthJointSolutionField.lowerField, τ x = x := by
  obtain ⟨ρ,τ,hτ,hfix,hρ⟩ := full_symplectic_lifts (actionEquiv σ)
    (actionMatrix_preserves σ)
  have hρσ : ρ = σ := actionHom_injective hρ
  subst ρ
  exact ⟨τ,hτ,hfix⟩

/-- The actual fifth and lower Picard--Vessiot factors intersect only
in the original rational-function field. -/
theorem fifth_lower_intersection (a : FifthSolutionField.Extension)
    (ha : algebraMap FifthSolutionField.Extension Joint a ∈
      FifthJointSolutionField.lowerField) :
    ∃ b : FifthComplex.K, algebraMap FifthComplex.K FifthSolutionField.Extension b = a := by
  apply fixed_element_mem_base
  intro σ
  obtain ⟨τ,hτ,hfix⟩ := lift_fifth_fixing_lower σ
  apply (algebraMap FifthSolutionField.Extension Joint).injective
  exact (hτ.compatible a).symm.trans (hfix _ ha)

end
end BinomialPowerSums.FifthRelativeFullImage
