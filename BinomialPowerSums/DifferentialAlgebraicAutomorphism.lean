import BinomialPowerSums.DifferentialAlgebraicConstants

/-!
# Lifting differential automorphisms to an algebraic closure

An automorphism of a characteristic-zero differential field extends to
its algebraic closure. Uniqueness of extension of the derivation proves
that the lifted automorphism is differential. This constructs the lift;
it does not assume a compatible automorphism of a larger field.
-/

namespace BinomialPowerSums.DifferentialAlgebraic

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] closureDifferential closureDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [CharZero F] [Differential F]

/-- An algebraic-closure automorphism extending the original automorphism
and fixing the original base field. -/
def closureAutomorphism (σ : F ≃ₐ[K] F) :
    AlgebraicClosure F ≃ₐ[K] AlgebraicClosure F :=
  { IsAlgClosure.equivOfEquiv (AlgebraicClosure F) (AlgebraicClosure F) σ.toRingEquiv with
    commutes' := fun a => by
      change IsAlgClosure.equivOfEquiv (AlgebraicClosure F) (AlgebraicClosure F)
        σ.toRingEquiv (algebraMap K (AlgebraicClosure F) a) = _
      rw [IsScalarTower.algebraMap_apply K F (AlgebraicClosure F),
        IsAlgClosure.equivOfEquiv_algebraMap]
      exact congrArg (algebraMap F (AlgebraicClosure F)) (σ.commutes a) }

omit [CharZero F] [Differential F] in
@[simp] theorem closureAutomorphism_algebraMap (σ : F ≃ₐ[K] F) (a : F) :
    closureAutomorphism σ (algebraMap F (AlgebraicClosure F) a) =
      algebraMap F (AlgebraicClosure F) (σ a) :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ _ _

/-- The chosen lift of a differential automorphism commutes with the
uniquely extended derivation. -/
theorem closureAutomorphism_differential (σ : F ≃ₐ[K] F)
    (hσ : ∀ a : F, (σ a)′ = σ a′) (x : AlgebraicClosure F) :
    (closureAutomorphism σ x)′ = closureAutomorphism σ x′ := by
  let e := closureAutomorphism σ
  let D : Derivation ℤ (AlgebraicClosure F) (AlgebraicClosure F) := {
    toFun := fun x => e.symm ((e x)′)
    map_add' := by intro x y; simp
    map_smul' := by intro a x; simp
    map_one_eq_zero' := by simp
    leibniz' := by intro x y; simp [Derivation.leibniz,smul_eq_mul] }
  have hD : D = closureDerivation F := by
    apply closureDerivation_unique F
    intro a
    change e.symm ((e (algebraMap F (AlgebraicClosure F) a))′) = _
    rw [closureAutomorphism_algebraMap, deriv_algebraMap, hσ,
      ← closureAutomorphism_algebraMap]
    exact e.symm_apply_apply _
  have h := congrArg e (DFunLike.congr_fun hD x)
  change e (e.symm ((e x)′)) = e x′ at h
  rw [e.apply_symm_apply] at h
  exact h

section Constants

variable {C : Type*} [Field C] [IsAlgClosed C]
  [Algebra C F]

/-- The constructed algebraic closure has exactly the original constants. -/
theorem closure_constants
    (hc : ∀ a : F, a′ = 0 → ∃ c : C, a = algebraMap C F c)
    (x : AlgebraicClosure F) (hx : x′ = 0) :
    ∃ c : C, x = algebraMap C (AlgebraicClosure F) c :=
  no_new_constants hc (Algebra.IsAlgebraic.isAlgebraic x) hx

/-- If the original automorphism fixes the constant field, its lift fixes
every differential constant of the algebraic closure. -/
theorem closureAutomorphism_fixes_constants
    (hc : ∀ a : F, a′ = 0 → ∃ c : C, a = algebraMap C F c)
    (σ : F ≃ₐ[K] F) (hC : ∀ c : C, σ (algebraMap C F c) = algebraMap C F c)
    (x : AlgebraicClosure F) (hx : x′ = 0) : closureAutomorphism σ x = x := by
  obtain ⟨c,rfl⟩ := closure_constants hc x hx
  rw [IsScalarTower.algebraMap_apply C F (AlgebraicClosure F),
    closureAutomorphism_algebraMap,hC]

end Constants

end
end BinomialPowerSums.DifferentialAlgebraic
