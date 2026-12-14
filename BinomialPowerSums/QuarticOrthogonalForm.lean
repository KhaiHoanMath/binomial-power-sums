import BinomialPowerSums.ThirdOrderConcomitant
import BinomialPowerSums.QuarticMonodromy

/-!
# The rational symmetric form of the ordinary quartic operator

The three coefficients of the form are polynomials in the original
parameter. Their differential identities are checked directly against
the certified scalar operator. The resulting form is nondegenerate and
horizontal after every differential field extension.
-/

namespace BinomialPowerSums.QuarticOrthogonal

open RelativePeriodAlgebra ThirdConcomitant
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false

variable {F : Type*} [Field F]

def h (z : F) : F := z^2*(1-12*z-64*z^2)
def k (z : F) : F := z*(1-18*z-128*z^2)
def l (z : F) : F := -(4*z+60*z^2)
def firstK (z : F) : F := 1-36*z-384*z^2
def firstL (z : F) : F := -(4+120*z)

def coefficients (z : F) : Fin 4 → F :=
  ![-(2*z+60*z^2), z*(1-40*z-444*z^2),
    3*z^2*(1-18*z-128*z^2), z^3*(1-12*z-64*z^2)]

theorem leading_factor (z : F) : coefficients z 3 = z*h z := by
  simp [coefficients,h]
  ring

theorem h_ne_zero {z : F} (hp : coefficients z 3 ≠ 0) : h z ≠ 0 := by
  intro hz
  apply hp
  rw [leading_factor,hz,mul_zero]

theorem identity_two (z : F) :
    (2*k z+k z)*coefficients z 3 = h z*coefficients z 2 := by
  simp [coefficients,h,k]
  ring

theorem identity_one (z : F) :
    (firstK z+l z)*coefficients z 3 = h z*coefficients z 1 := by
  simp [coefficients,h,l,firstK]
  ring

theorem identity_zero (z : F) :
    firstL z*coefficients z 3 = 2*h z*coefficients z 0 := by
  simp [coefficients,h,firstL]
  ring

section Differential
variable [Differential F]

private theorem derivative_numeral (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : F)′ = 0 := Derivation.map_natCast Differential.deriv n

theorem derivative_h {z : F} (hz : z′ = 1) : (h z)′ = 2*k z := by
  simp only [h,k,Derivation.leibniz,Derivation.leibniz_pow,map_sub,
    derivative_numeral,Derivation.map_one_eq_zero,hz,smul_eq_mul,nsmul_eq_mul]
  ring

theorem derivative_k {z : F} (hz : z′ = 1) : (k z)′ = firstK z := by
  simp only [k,firstK,Derivation.leibniz,Derivation.leibniz_pow,map_sub,
    derivative_numeral,Derivation.map_one_eq_zero,hz,smul_eq_mul,nsmul_eq_mul]
  ring

theorem derivative_l {z : F} (hz : z′ = 1) : (l z)′ = firstL z := by
  simp only [l,firstL,Derivation.leibniz,Derivation.leibniz_pow,map_add,map_neg,
    derivative_numeral,hz,smul_eq_mul,nsmul_eq_mul]
  ring
end Differential

abbrev QK := RatFunc ℚ

theorem operator_as_values (i : Fin 4) :
    QuarticJet.Frobenius.rationalOperator i = coefficients (RatFunc.X : QK) i := by
  fin_cases i <;>
    simp [QuarticJet.Frobenius.rationalOperator,QuarticJet.Frobenius.polynomialOperator,
      coefficients,map_mul,map_pow,map_neg,map_sub,map_add,map_ofNat]

theorem parameter_h_ne_zero : h (RatFunc.X : QK) ≠ 0 := by
  apply h_ne_zero
  rw [← operator_as_values]
  exact QuarticJet.Frobenius.rationalOperator_leading_ne_zero

def rationalPairing : LinearMap.BilinForm QK (Fin 3 → QK) :=
  pairing (h RatFunc.X) (k RatFunc.X) (l RatFunc.X)

theorem rationalPairing_nondegenerate : rationalPairing.Nondegenerate :=
  pairing_nondegenerate parameter_h_ne_zero

variable (F : Type*) [Field F] [Algebra QK F]

def extendedOperator : Fin 4 → F :=
  fun i => algebraMap QK F (QuarticJet.Frobenius.rationalOperator i)

def extendedPairing : LinearMap.BilinForm F (Fin 3 → F) :=
  pairing (algebraMap QK F (h RatFunc.X))
    (algebraMap QK F (k RatFunc.X)) (algebraMap QK F (l RatFunc.X))

theorem extendedPairing_symmetric (a b : Fin 3 → F) :
    extendedPairing F a b = extendedPairing F b a := pairing_symmetric _ _ _ _ _

theorem extendedPairing_nondegenerate : (extendedPairing F).Nondegenerate :=
  pairing_nondegenerate ((map_ne_zero_iff _ (algebraMap QK F).injective).mpr
    parameter_h_ne_zero)

variable [Differential F] [DifferentialAlgebra QK F]

theorem horizontal {y z : F}
    (hy : equation (extendedOperator F) y = 0)
    (hz : equation (extendedOperator F) z = 0) :
    (extendedPairing F (jet y) (jet z))′ = 0 := by
  apply derivative_eq_zero (extendedOperator F) (y := y) (z := z) _ _ _ _ _ hy hz
  · exact (map_ne_zero_iff _ (algebraMap QK F).injective).mpr
      QuarticJet.Frobenius.rationalOperator_leading_ne_zero
  · rw [deriv_algebraMap,derivative_h rationalParameter_X,map_mul,map_ofNat]
  · rw [deriv_algebraMap,derivative_h rationalParameter_X]
    have he := congrArg (algebraMap QK F) (identity_two (RatFunc.X : QK))
    simpa only [map_mul,map_add,map_ofNat,← operator_as_values,extendedOperator] using he
  · rw [deriv_algebraMap,derivative_k rationalParameter_X]
    have he := congrArg (algebraMap QK F) (identity_one (RatFunc.X : QK))
    simpa only [map_mul,map_add,← operator_as_values,extendedOperator] using he
  · rw [deriv_algebraMap,derivative_l rationalParameter_X]
    have he := congrArg (algebraMap QK F) (identity_zero (RatFunc.X : QK))
    simpa only [map_mul,map_ofNat,← operator_as_values,extendedOperator] using he

end
end BinomialPowerSums.QuarticOrthogonal
