import BinomialPowerSums.FifthFullGalois
import BinomialPowerSums.CompanionJetsGroup

/-!
# Fullness of separating fifth-power translation blocks

For the actual fifth-power differential Galois representation, invariance
and separation of the companion columns force a translation subspace
to be the whole space. Every group-theoretic input is discharged here:
nonzero vector orbits follow from the proved full symplectic image, and
the actual conifold translation supplies the rank-one perturbation.
-/

namespace BinomialPowerSums.FifthTranslationBlock

open FifthSolutionField FifthConifoldCoordinates FifthConifoldTranslations
open FifthTransvectionOrbit
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Every nonzero vector has a spanning orbit under actual differential
automorphisms of the homogeneous fifth-power field. -/
theorem orbit_span (v : Vector) (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun σ : Automorphism =>
      (actionMatrix σ).mulVec v) = ⊤ := by
  apply top_unique
  intro w _
  by_cases hw : w = 0
  · subst w
    exact Submodule.zero_mem _
  · obtain ⟨σ,hσ⟩ := full_nonzero_orbit_of_irreducible
      representation_irreducible v w hv hw
    exact Submodule.subset_span ⟨σ,hσ⟩

/-- The actual conifold automorphism is a nontrivial rank-one
perturbation of the identity. -/
theorem rank_one_automorphism :
    ∃ (σ : Automorphism) (v : Vector) (φ : Module.Dual ℂ Vector),
      v ≠ 0 ∧ φ ≠ 0 ∧ ∀ w, (actionMatrix σ).mulVec w-w = φ w • v := by
  refine ⟨conifoldTranslation 1,vanishingVector,logarithmicCoefficient,
    vanishingVector_ne_zero,?_,?_⟩
  · intro h
    have he := logarithmicCoefficient_at_logarithmicPoint
    rw [h,LinearMap.zero_apply] at he
    exact zero_ne_one he
  · intro w
    rw [actionMatrix_mulVec,one_smul,add_sub_cancel_left,nilpotentMap_formula]

/-- Any invariant translation subspace separating all constant linear
combinations of the companion columns is the full translation space. -/
theorem full_of_invariant_separating {I : Type*} [Fintype I]
    (N : Submodule ℂ (I → Vector))
    (hinv : ∀ x ∈ N, ∀ σ : Automorphism,
      (fun j => (actionMatrix σ).mulVec (x j)) ∈ N)
    (hsep : ∀ c : I → ℂ, (∀ x ∈ N, ∑ j, c j • x j = 0) → c = 0) :
    N = ⊤ := by
  apply top_unique
  intro y _
  apply CompanionJets.full_translation_block N LinearMap.id LinearMap.id
    (fun σ : Automorphism => (actionMatrix σ).mulVecLin) (fun _ => rfl)
    (fun v hv => orbit_span v hv) ?_ rank_one_automorphism hsep y
  intro x hx σ
  exact N.sub_mem (hinv x hx σ) hx

end
end BinomialPowerSums.FifthTranslationBlock
