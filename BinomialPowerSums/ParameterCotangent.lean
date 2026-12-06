import BinomialPowerSums.RationalParameterDerivative
import BinomialPowerSums.RelativePeriodAlgebra
import Mathlib.Algebra.Module.Rat
import Mathlib.RingTheory.Kaehler.Basic

/-! # The parameter direction in absolute Kähler differentials

A lift of d/dz splits the cotangent sequence of a Q(z)-algebra. The
inverse sends a relative differential da to d_Q a minus its parameter
derivative times dz. The formulas hold also on polar localizations.
-/

namespace BinomialPowerSums.ParameterCotangent

open KaehlerDifferential RelativePeriodAlgebra
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
local notation "K" => RatFunc ℚ

private instance fracEtale : Algebra.FormallyEtale (Polynomial ℚ) K :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial ℚ))

/-- Every derivation on the parameter field is determined by its value on z. -/
theorem rational_chain_rule {M : Type*} [AddCommGroup M] [Module K M] [Module ℚ M]
    [IsScalarTower ℚ K M] (δ : Derivation ℚ K M) (r : K) :
    δ r = (rationalParameter.deriv r) • δ RatFunc.X := by
  let : Module (Polynomial ℚ) M := Module.compHom M (algebraMap (Polynomial ℚ) K)
  have : IsScalarTower (Polynomial ℚ) K M := IsScalarTower.of_compHom (Polynomial ℚ) K M
  have : IsScalarTower ℚ (Polynomial ℚ) M := IsScalarTower.of_algebraMap_smul fun q m => by
    change algebraMap (Polynomial ℚ) K (algebraMap ℚ (Polynomial ℚ) q) • m = q • m
    rw [← IsScalarTower.algebraMap_apply, algebraMap_smul]
  let Δ : Derivation ℚ K K := liftEtale K (Polynomial.derivative' (R := ℚ))
  let e := (LinearMap.toSpanSingleton K M (δ RatFunc.X)).compDer Δ
  have h : δ = e := by
    apply etale_derivation_ext (A := Polynomial ℚ) K
    intro p
    have he : δ.compAlgebraMap (Polynomial ℚ) = e.compAlgebraMap (Polynomial ℚ) := by
      apply Polynomial.derivation_ext
      change δ (algebraMap (Polynomial ℚ) K Polynomial.X) = Δ (algebraMap (Polynomial ℚ) K Polynomial.X) • δ RatFunc.X
      dsimp only [Δ]
      rw [liftEtale_algebraMap,Polynomial.derivative'_apply,Polynomial.derivative_X,
        map_one,one_smul,RatFunc.algebraMap_X]
    exact Derivation.congr_fun he p
  exact Derivation.congr_fun h r

variable (S : Type*) [CommRing S] [Algebra ℚ S] [Algebra K S] [IsScalarTower ℚ K S]

/-- The absolute differential of the parameter on the given algebra. -/
def dz : Ω[S⁄ℚ] := D ℚ S (algebraMap K S RatFunc.X)

theorem absoluteD_scalar (r : K) :
    D ℚ S (algebraMap K S r) = algebraMap K S (rationalParameter.deriv r) • dz S := by
  rw [algebraMap_smul]
  exact rational_chain_rule ((D ℚ S).compAlgebraMap K) r

variable (P : Derivation ℤ S S)

/-- The lift of the parameter derivation is Q-linear on the underlying vector space. -/
def parameterQ : Derivation ℚ S S where
  toLinearMap :=
    { toFun := P
      map_add' := map_add P
      map_smul' := map_rat_smul P.toLinearMap.toAddMonoidHom }
  map_one_eq_zero' := P.map_one_eq_zero
  leibniz' := P.leibniz

private def corrected : Derivation ℚ S Ω[S⁄ℚ] :=
  D ℚ S - (LinearMap.toSpanSingleton S Ω[S⁄ℚ] (dz S)).compDer (parameterQ S P)

omit [IsScalarTower ℚ K S] in
@[simp] private theorem corrected_apply (a : S) :
    corrected S P a = D ℚ S a - P a • dz S := rfl

variable (hP : ∀ r : K, P (algebraMap K S r) = algebraMap K S (rationalParameter.deriv r))

/-- Subtracting the parameter component of the absolute differential gives
a derivation relative to the parameter field. -/
def spatialD : Derivation K S Ω[S⁄ℚ] where
  toLinearMap :=
    { toFun := corrected S P
      map_add' := map_add _
      map_smul' := fun r a => by
        change corrected S P (r • a) = r • corrected S P a
        rw [Algebra.smul_def,Derivation.leibniz,corrected_apply S P (algebraMap K S r),
          absoluteD_scalar,hP,sub_self,smul_zero,add_zero,algebraMap_smul] }
  map_one_eq_zero' := (corrected S P).map_one_eq_zero
  leibniz' := (corrected S P).leibniz

@[simp] theorem spatialD_apply (a : S) : spatialD S P hP a = D ℚ S a - P a • dz S := rfl

/-- The usual projection to relative forms together with the parameter coefficient. -/
def coordinates : Ω[S⁄ℚ] →ₗ[S] Ω[S⁄K] × S :=
  (KaehlerDifferential.map ℚ K S S).prod (parameterQ S P).liftKaehlerDifferential

omit [IsScalarTower ℚ K S] in
@[simp] theorem coordinates_D (a : S) : coordinates S P (D ℚ S a) = (D K S a,P a) := by
  apply Prod.ext
  · exact KaehlerDifferential.map_D ℚ K S S a
  · exact Derivation.liftKaehlerDifferential_comp_D _ a

omit [IsScalarTower ℚ K S] in
include hP in
@[simp] theorem coordinates_dz : coordinates S P (dz S) = (0,1) := by
  rw [dz,coordinates_D,Derivation.map_algebraMap,hP,rationalParameter_X,map_one]

/-- The splitting of the transitivity sequence given by the chosen lift. -/
def split : Ω[S⁄ℚ] ≃ₗ[S] Ω[S⁄K] × S := by
  let sec := (spatialD S P hP).liftKaehlerDifferential
  let back := sec.coprod (LinearMap.toSpanSingleton S Ω[S⁄ℚ] (dz S))
  apply LinearEquiv.ofLinearMap (coordinates S P) back
  · apply LinearMap.ext
    rintro ⟨v,a⟩
    change coordinates S P (sec v + a • dz S) = (v,a)
    have h : (coordinates S P).comp sec = LinearMap.inl S Ω[S⁄K] S := by
      apply Derivation.liftKaehlerDifferential_unique
      apply Derivation.ext
      intro x
      change coordinates S P (sec (D K S x)) = (D K S x,0)
      rw [show sec (D K S x) = D ℚ S x - P x • dz S from Derivation.liftKaehlerDifferential_comp_D _ _,
        map_sub,map_smul,coordinates_D,coordinates_dz S P hP]
      apply Prod.ext <;> simp
    rw [map_add,map_smul,coordinates_dz S P hP,show coordinates S P (sec v) = (v,0) from LinearMap.congr_fun h v]
    apply Prod.ext <;> simp
  · apply Derivation.liftKaehlerDifferential_unique
    ext x
    change back (coordinates S P (D ℚ S x)) = D ℚ S x
    rw [coordinates_D]
    change sec (D K S x) + P x • dz S = _
    rw [show sec (D K S x) = D ℚ S x - P x • dz S from Derivation.liftKaehlerDifferential_comp_D _ _,
      sub_add_cancel]

@[simp] theorem split_D (a : S) : split S P hP (D ℚ S a) = (D K S a,P a) := coordinates_D S P a

end
end BinomialPowerSums.ParameterCotangent
