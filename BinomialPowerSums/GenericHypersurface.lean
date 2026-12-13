import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Maps

/-! # The generic equation `1 - z S = 0`

For a rational affine coordinate algebra `R` and a function `S`, first invert
`S`, then take the generic fibre of the function `S⁻¹`.  This construction
is characterized by the equation `z S = 1`.  It is the actual hypersurface
in the scalar extension of `Spec R`, including its scheme structure.
-/

namespace BinomialPowerSums.GenericHypersurface

open scoped TensorProduct
noncomputable section

variable (R : Type) [CommRing R] [Algebra ℚ R]
local notation "K" => RatFunc ℚ
local notation "P" => Polynomial ℚ

/-- A copy of the principal localization, with its separate parameter map. -/
def Family (S : R) := Localization.Away S

instance (S : R) : CommRing (Family R S) := inferInstanceAs (CommRing (Localization.Away S))
instance (S : R) : Algebra R (Family R S) := inferInstanceAs (Algebra R (Localization.Away S))
instance (S : R) : Algebra ℚ (Family R S) := inferInstanceAs (Algebra ℚ (Localization.Away S))
instance (S : R) : IsScalarTower ℚ R (Family R S) :=
  inferInstanceAs (IsScalarTower ℚ R (Localization.Away S))
instance (S : R) : IsLocalization.Away S (Family R S) :=
  inferInstanceAs (IsLocalization.Away S (Localization.Away S))

/-- The affine-line parameter is the inverse of the given function. -/
instance parameterAlgebra (S : R) : Algebra P (Family R S) :=
  (Polynomial.aeval (IsLocalization.Away.invSelf S : Family R S)).toRingHom.toAlgebra

instance parameterTower (S : R) : IsScalarTower ℚ P (Family R S) :=
  IsScalarTower.of_algebraMap_eq fun a => (Polynomial.aeval_C _ a).symm

@[simp] theorem parameter_X (S : R) :
    algebraMap P (Family R S) Polynomial.X = IsLocalization.Away.invSelf S :=
  Polynomial.aeval_X _

instance familyFiniteType (S : R) [Algebra.FiniteType ℚ R] :
    Algebra.FiniteType ℚ (Family R S) :=
  inferInstanceAs (Algebra.FiniteType ℚ (Localization.Away S))

instance familyParameterFiniteType (S : R) [Algebra.FiniteType ℚ R] :
    Algebra.FiniteType P (Family R S) :=
  Algebra.FiniteType.of_restrictScalars_finiteType ℚ P (Family R S)

/-- The generic hypersurface over the original rational parameter field. -/
abbrev Fiber (S : R) := K ⊗[P] Family R S

/-- The original coordinate algebra maps into the generic hypersurface. -/
def coordinates (S : R) : R →ₐ[ℚ] Fiber R S :=
  (Algebra.TensorProduct.includeRight.restrictScalars ℚ).comp
    (Algebra.algHom ℚ R (Family R S))

theorem parameter_eq_inverse (S : R) :
    algebraMap K (Fiber R S) RatFunc.X =
      Algebra.TensorProduct.includeRight (IsLocalization.Away.invSelf S : Family R S) := by
  change RatFunc.X ⊗ₜ[P] (1 : Family R S) = 1 ⊗ₜ[P] IsLocalization.Away.invSelf S
  simpa only [RatFunc.algebraMap_X, parameter_X] using
    (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := P)
      (A := K) (B := Family R S) Polynomial.X)

/-- The defining equation holds in the full coordinate algebra, before taking
any radical or selecting an irreducible component. -/
theorem equation (S : R) :
    algebraMap K (Fiber R S) RatFunc.X * coordinates R S S = 1 := by
  rw [parameter_eq_inverse]
  change Algebra.TensorProduct.includeRight (IsLocalization.Away.invSelf S : Family R S) *
    Algebra.TensorProduct.includeRight (algebraMap R (Family R S) S) = 1
  rw [← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]

section Universal

variable {R}
variable (S : R) {B : Type} [CommRing B] [Algebra K B]
    [Algebra P B] [IsScalarTower P K B]
    [Algebra ℚ B] [IsScalarTower ℚ P B]

private def familyLift (g : R →ₐ[ℚ] B)
    (hg : algebraMap K B RatFunc.X * g S = 1) : Family R S →+* B :=
  IsLocalization.Away.lift S (g := g.toRingHom)
    (IsUnit.of_mul_eq_one_right _ hg)

omit [Algebra P B] [IsScalarTower P K B] [IsScalarTower ℚ P B] in
private theorem familyLift_coordinates (g : R →ₐ[ℚ] B)
    (hg : algebraMap K B RatFunc.X * g S = 1) (a : R) :
    familyLift S g hg (algebraMap R (Family R S) a) = g a :=
  IsLocalization.Away.lift_eq S _ a

omit [Algebra P B] [IsScalarTower P K B] [IsScalarTower ℚ P B] in
private theorem familyLift_inverse (g : R →ₐ[ℚ] B)
    (hg : algebraMap K B RatFunc.X * g S = 1) :
    familyLift S g hg (IsLocalization.Away.invSelf S : Family R S) =
      algebraMap K B RatFunc.X := by
  apply (IsUnit.of_mul_eq_one_right _ hg).mul_left_inj.mp
  change familyLift S g hg (IsLocalization.Away.invSelf S) * g S =
    algebraMap K B RatFunc.X * g S
  rw [← familyLift_coordinates S g hg S, ← map_mul, mul_comm,
    IsLocalization.Away.mul_invSelf, map_one, familyLift_coordinates, hg]

private def familyLiftAlg (g : R →ₐ[ℚ] B)
    (hg : algebraMap K B RatFunc.X * g S = 1) : Family R S →ₐ[P] B where
  toRingHom := familyLift S g hg
  commutes' := by
    intro p
    have h : (familyLift S g hg).comp (algebraMap P (Family R S)) = algebraMap P B := by
      apply Polynomial.ringHom_ext
      · intro a
        change familyLift S g hg (algebraMap P (Family R S) (algebraMap ℚ P a)) =
          algebraMap P B (algebraMap ℚ P a)
        rw [← IsScalarTower.algebraMap_apply ℚ P (Family R S),
          ← IsScalarTower.algebraMap_apply ℚ P B,
          IsScalarTower.algebraMap_apply ℚ R (Family R S), familyLift_coordinates,
          g.commutes]
      · rw [RingHom.comp_apply, parameter_X, familyLift_inverse,
          IsScalarTower.algebraMap_apply P K B, RatFunc.algebraMap_X]
    exact DFunLike.congr_fun h p

/-- A map satisfying `z S = 1` extends to the generic hypersurface. -/
def lift (g : R →ₐ[ℚ] B) (hg : algebraMap K B RatFunc.X * g S = 1) :
    Fiber R S →ₐ[K] B :=
  Algebra.TensorProduct.lift (Algebra.ofId K B) (familyLiftAlg S g hg)
    (fun _ _ => Commute.all _ _)

@[simp] theorem lift_coordinates (g : R →ₐ[ℚ] B)
    (hg : algebraMap K B RatFunc.X * g S = 1) (a : R) :
    lift S g hg (coordinates R S a) = g a := by
  change algebraMap K B 1 * familyLift S g hg (algebraMap R (Family R S) a) = _
  rw [map_one, one_mul, familyLift_coordinates]

omit [Algebra ℚ B] [IsScalarTower ℚ P B] in
/-- The coordinates and the fixed parameter determine a map uniquely. -/
theorem hom_ext {f g : Fiber R S →ₐ[K] B}
    (h : ∀ a : R, f (coordinates R S a) = g (coordinates R S a)) : f = g := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers S)
    ext a
    exact h a

/-- The universal property identifies this construction with the complete
closed subscheme cut out by `1 - z S` in the scalar-extended affine variety. -/
theorem existsUnique_lift (g : R →ₐ[ℚ] B)
    (hg : algebraMap K B RatFunc.X * g S = 1) :
    ∃! f : Fiber R S →ₐ[K] B, ∀ a : R, f (coordinates R S a) = g a := by
  refine ⟨lift S g hg, lift_coordinates S g hg, ?_⟩
  intro f hf
  exact hom_ext S fun a => (hf a).trans (lift_coordinates S g hg a).symm

end Universal

end
end BinomialPowerSums.GenericHypersurface
