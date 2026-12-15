import BinomialPowerSums.QuarticFifthRelativeSymplectic
import BinomialPowerSums.QuarticCompanionFifthRelativeTranslations
import BinomialPowerSums.FifthFullGalois
import BinomialPowerSums.SymplecticTransvectionGeneration

/-!
# Full fifth symplectic action while fixing the quartic solution field

The actual relative image is stable under conjugation by the full fifth
group and contains its complete conifold transvection subgroup. Full
nonzero vector orbits carry this axis to every other axis. Elementary
symplectic transvection generation then supplies every fifth automorphism
with a joint lift fixing the complete augmented quartic solution field.
-/

namespace BinomialPowerSums.QuarticCompanionFifthRelative

open RelativePeriodAlgebra FifthComplex FifthConifoldCoordinates FifthTransvectionOrbit
  SymplecticTransvectionClosure
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
set_option backward.isDefEq.respectTransparency false

/-- The relative image is the whole actual fifth differential Galois group. -/
theorem every_fifth_supported (σ : FifthSolutionField.Automorphism) : σ ∈ supported := by
  rw [QuarticFifthRelative.fifth_subgroup_eq_top_of_conifold_translations supported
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
end BinomialPowerSums.QuarticCompanionFifthRelative
