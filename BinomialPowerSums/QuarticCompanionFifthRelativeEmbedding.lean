import BinomialPowerSums.QuarticFifthRelativeEmbedding
import BinomialPowerSums.QuarticCompanionFifthRelativeSymplectic

/-! # Relative action for every embedding over the augmented quartic factor -/

namespace BinomialPowerSums.QuarticCompanionFifthRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] fifthAlgebra fifthTower fifthDifferentialAlgebra fundamentalUnit_generates
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
set_option backward.isDefEq.respectTransparency false

/-- Every actual differential embedding of the fifth field into the joint
field is conjugate to the compatible conifold embedding. -/
theorem embedding_conjugate (f : FifthSolutionField.Extension →ₐ[K] Extension)
    (hf : ∀ x, f x′ = (f x)′) :
    ∃ ν : Extension ≃ₐ[K] Extension, IsDifferential ν ∧
      ∀ x, ν (fifthEmbedding x) = f x := by
  exact exists_differential_embedding_extension constants constant_derivative
    QuarticCompanionFifthJoint.systemMatrix fundamentalUnit fundamentalUnit_equation f hf

/-- The full supported fifth action is independent of the chosen actual
differential embedding into the joint field. -/
theorem exists_supported_extension_of_embedding
    (f : FifthSolutionField.Extension →ₐ[K] Extension)
    (hf : ∀ x, f x′ = (f x)′) (σ : FifthSolutionField.Automorphism) :
    ∃ τ : Extension ≃ₐ[K] Extension, IsDifferential τ ∧
      (∀ x ∈ quarticField, τ x = x) ∧ ∀ x, τ (f x) = f (σ.val x) := by
  obtain ⟨ν,hν,heν⟩ := embedding_conjugate f hf
  obtain ⟨υ,hυ,hqυ,heυ⟩ := every_fifth_supported σ
  let τ := ν*υ*ν⁻¹
  have hτ : IsDifferential τ :=
    differential_mul (differential_mul hν hυ) (differential_inv hν)
  have hqτ : FixesQuartic τ := by
    intro x hx
    change ν (υ (ν.symm x)) = x
    rw [hqυ _ (quartic_stable ν⁻¹ (differential_inv hν) x hx),ν.apply_symm_apply]
  refine ⟨τ,hτ,fun x hx => fixesQuartic_field hqτ x hx,?_⟩
  intro x
  change ν (υ (ν.symm (f x))) = f (σ.val x)
  rw [← heν x,ν.symm_apply_apply,heυ,heν]

end
end BinomialPowerSums.QuarticCompanionFifthRelative
