import BinomialPowerSums.FifthSymplecticCoefficients
import BinomialPowerSums.HigherSymplecticConcomitant

/-!
# A nondegenerate horizontal alternating form for AESZ 22

The coefficients are rational functions in the original parameter.
After any differential field embedding, the pairing of two solutions
of the certified fifth-power operator is constant. This is an actual
operator identity, independent of Picard–Vessiot comparison results.
-/

namespace BinomialPowerSums.FifthSymplectic

open RelativePeriodAlgebra FourthConcomitant
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false

abbrev QK := RatFunc ℚ

theorem operator_as_values (i : Fin 5) : FifthFrobenius.rationalOperator i =
    FifthLocal.ordinaryCoefficients (RatFunc.X : QK) i := by
  fin_cases i <;>
    simp [FifthFrobenius.rationalOperator,FifthLocal.ordinaryCoefficients,
      FifthLocal.ordinaryPolynomials,map_mul,map_pow,map_sub,map_add,map_ofNat]

theorem leading_ne_zero : FifthLocal.ordinaryCoefficients (RatFunc.X : QK) 4 ≠ 0 := by
  rw [← operator_as_values]
  exact FifthFrobenius.rationalOperator_leading_ne_zero

theorem parameter_denominator_ne_zero : denominator (RatFunc.X : QK) ≠ 0 :=
  denominator_ne_zero leading_ne_zero

theorem parameter_h_ne_zero : h (RatFunc.X : QK) ≠ 0 := h_ne_zero leading_ne_zero

/-- The global rational alternating form in the ordinary derivative frame. -/
def rationalPairing : LinearMap.BilinForm QK (Fin 4 → QK) :=
  pairing (h RatFunc.X) (first RatFunc.X) (k RatFunc.X)

theorem rationalPairing_alternating : rationalPairing.IsAlt := pairing_alternating _ _ _

theorem rationalPairing_nondegenerate : rationalPairing.Nondegenerate :=
  pairing_nondegenerate parameter_h_ne_zero

variable (F : Type*) [Field F] [Algebra QK F]

def extendedOperator : Fin 5 → F := fun i => algebraMap QK F (FifthFrobenius.rationalOperator i)

def extendedPairing : LinearMap.BilinForm F (Fin 4 → F) :=
  pairing (algebraMap QK F (h RatFunc.X))
    (algebraMap QK F (first RatFunc.X)) (algebraMap QK F (k RatFunc.X))

theorem extendedPairing_alternating : (extendedPairing F).IsAlt := pairing_alternating _ _ _

theorem extendedPairing_nondegenerate : (extendedPairing F).Nondegenerate :=
  pairing_nondegenerate ((map_ne_zero_iff _ (algebraMap QK F).injective).mpr
    parameter_h_ne_zero)

variable [Differential F] [DifferentialAlgebra QK F]

private theorem derivative_extended_h :
    (algebraMap QK F (h RatFunc.X))′ = algebraMap QK F (first RatFunc.X) := by
  rw [deriv_algebraMap,derivative_h rationalParameter_X parameter_denominator_ne_zero]

private theorem derivative_extended_first :
    (algebraMap QK F (first RatFunc.X))′ = algebraMap QK F (second RatFunc.X) := by
  rw [deriv_algebraMap,derivative_first rationalParameter_X parameter_denominator_ne_zero]

private theorem derivative_extended_k :
    (algebraMap QK F (k RatFunc.X))′ = algebraMap QK F (kFirst RatFunc.X) := by
  rw [deriv_algebraMap,derivative_k rationalParameter_X parameter_denominator_ne_zero]

/-- The rational alternating form is horizontal on pairs of solutions
of the actual fifth-power operator in every differential extension. -/
theorem horizontal {y z : F}
    (hy : equation (extendedOperator F) y = 0)
    (hz : equation (extendedOperator F) z = 0) :
    (extendedPairing F (jet y) (jet z))′ = 0 := by
  unfold extendedPairing
  rw [← derivative_extended_h]
  apply derivative_eq_zero (extendedOperator F) (y := y) (z := z) _ _ _ _ hy hz
  · exact (map_ne_zero_iff _ (algebraMap QK F).injective).mpr
      FifthFrobenius.rationalOperator_leading_ne_zero
  · rw [derivative_extended_h]
    have he := congrArg (algebraMap QK F)
      (identity_three (RatFunc.X : QK) parameter_denominator_ne_zero)
    simpa only [map_mul,map_ofNat,← operator_as_values,extendedOperator] using he
  · rw [derivative_extended_h,derivative_extended_first]
    have he := congrArg (algebraMap QK F)
      (identity_two (RatFunc.X : QK) parameter_denominator_ne_zero)
    simpa only [map_mul,map_add,← operator_as_values,extendedOperator] using he
  · rw [derivative_extended_k]
    have he := congrArg (algebraMap QK F)
      (identity_one (RatFunc.X : QK) parameter_denominator_ne_zero)
    simpa only [map_mul,← operator_as_values,extendedOperator] using he

end
end BinomialPowerSums.FifthSymplectic
