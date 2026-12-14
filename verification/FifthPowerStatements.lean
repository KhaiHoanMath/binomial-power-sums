import BinomialPowerSums.FifthCompanionShiftedBasis
import BinomialPowerSums.FifthCompanionGaloisTranslations

/-!
# Explicit statement checks for the fifth-power continuation

These are proved contracts with the intended quantifiers, indices,
coefficient fields and actual series written in their conclusions.
They supplement declaration-name and axiom audits. They are not a
claim of having run an external statement-comparison service.
-/

namespace BinomialPowerSums.Verification.FifthPowerStatements

open CompanionJets
open scoped Differential LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 2000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

section Representatives

variable (B : Module.Basis (Fin 3) ℚ (Label.solutions (Label.ordinary 2)))
    (U : Fin 3 → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) = (B i).val)
include B hU

/-- Each of the three rows has its own unrestricted starting order.
The conclusion concerns twelve actual Laurent-series derivatives. -/
theorem independent_shifts (k : Fin 3 → ℕ) :
    AlgebraicIndependent K
      (fun p : Fin 3 × Fin 4 => jet (U p.1) (k p.1+p.2.val)) :=
  FifthCompanionShiftedBasis.twelve_independent B U hU k

/-- The right-hand side includes all derivatives, with no finite-order
restriction hidden in the definition of the field. -/
theorem all_derivatives_generated (k : Fin 3 → ℕ) :
    IntermediateField.adjoin K
      (Set.range fun p : Fin 3 × Fin 4 => jet (U p.1) (k p.1+p.2.val)) =
    IntermediateField.adjoin K
      (Set.range fun p : Fin 3 × ℕ => jet (U p.1) p.2) :=
  FifthCompanionShiftedBasis.twelve_generate B U hU k

/-- Every ordering and every row gives relative transcendence degree
four over all derivatives of the preceding representative rows. -/
theorem each_relative_degree_four (ord : Fin 3 → ℕ) (i : Fin 3) :
    Algebra.trdeg
      (IntermediateField.adjoin K
        {x : L | ∃ j : Fin 3, ord j < ord i ∧ ∃ n : ℕ, jet (U j) n = x})
      (IntermediateField.adjoin
        (IntermediateField.adjoin K
          {x : L | ∃ j : Fin 3, ord j < ord i ∧ ∃ n : ℕ, jet (U j) n = x})
        (Set.range (jet (U i)))) = 4 :=
  FifthCompanionShiftedBasis.increments B U hU ord i

end Representatives

section DifferentialImage

attribute [local instance] FifthSolutionField.baseAlgebra FifthCompanionField.baseAlgebra
attribute [local instance] FifthSolutionField.differential FifthCompanionField.differential
attribute [local instance] FifthCompanionField.homogeneousAlgebra
attribute [local instance] FifthCompanionField.homogeneousTower

local notation "H" => FifthSolutionField.Extension
local notation "A" => FifthCompanionField.Extension

/-- Every certified symplectic action and every independently prescribed
pair of four-dimensional homogeneous translation columns occurs on the
actual augmented differential field. -/
theorem full_augmented_image
    (g : FifthSolutionField.symplecticGroup) (d : Fin 2 → Fin 4 → ℂ) :
    ∃ τ : A ≃ₐ[K] A, (∀ x : A, (τ x)′ = τ x′) ∧
      (∀ (c : Fin 4 → ℂ) (v : FifthComplex.Module),
        τ (algebraMap H A (FifthConifoldCoordinates.originSystem c v)) =
        algebraMap H A (FifthConifoldCoordinates.originSystem (g.val c) v)) ∧
      (∀ (j : Fin 2) (v : FifthComplex.Module),
        τ (FifthCompanionField.companionFunctional j v) =
          FifthCompanionField.companionFunctional j v+
          algebraMap H A (FifthConifoldCoordinates.originSystem (d j) v)) :=
  FifthCompanionGalois.full_affine_symplectic_image g d

/-- Conversely, an arbitrary differential automorphism has a symplectic
homogeneous action and constant translation coordinates. Together with
`full_augmented_image`, this specifies both inclusions of the actual image. -/
theorem augmented_image_has_no_extra_actions (τ : A ≃ₐ[K] A)
    (hτ : ∀ x : A, (τ x)′ = τ x′) :
    ∃ g : FifthSolutionField.symplecticGroup, ∃ d : Fin 2 → Fin 4 → ℂ,
      (∀ (c : Fin 4 → ℂ) (v : FifthComplex.Module),
        τ (algebraMap H A (FifthConifoldCoordinates.originSystem c v)) =
        algebraMap H A (FifthConifoldCoordinates.originSystem (g.val c) v)) ∧
      (∀ (j : Fin 2) (v : FifthComplex.Module),
        τ (FifthCompanionField.companionFunctional j v) =
          FifthCompanionField.companionFunctional j v+
          algebraMap H A (FifthConifoldCoordinates.originSystem (d j) v)) := by
  obtain ⟨σ,d,hB,hU⟩ := FifthCompanionGalois.every_differential_automorphism τ hτ
  refine ⟨FifthSolutionField.differentialGaloisEquiv σ,d,?_,hU⟩
  intro c v
  rw [hB,FifthConifoldCoordinates.originSystem_action]
  rfl

end DifferentialImage

end
end BinomialPowerSums.Verification.FifthPowerStatements
