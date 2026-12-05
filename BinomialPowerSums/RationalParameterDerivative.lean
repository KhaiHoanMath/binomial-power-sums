import BinomialPowerSums.EtaleDerivations
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Derivation.DifferentialRing

/-! # The parameter derivative on the rational function field -/

namespace BinomialPowerSums.RelativePeriodAlgebra

noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

private theorem rationalFunction_formallyEtale :
    Algebra.FormallyEtale (Polynomial ℚ) (RatFunc ℚ) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial ℚ))

/-- The ordinary derivative on the parameter field `ℚ(z)`. -/
@[instance_reducible] def rationalParameter : Differential (RatFunc ℚ) := by
  letI := rationalFunction_formallyEtale
  exact ⟨(liftEtale (RatFunc ℚ) (Polynomial.derivative' (R := ℚ))).restrictScalars ℤ⟩

@[simp] theorem rationalParameter_algebraMap (p : Polynomial ℚ) :
    rationalParameter.deriv (algebraMap _ (RatFunc ℚ) p) = algebraMap _ _ p.derivative := by
  let := rationalFunction_formallyEtale
  exact liftEtale_algebraMap (RatFunc ℚ) Polynomial.derivative' p

@[simp] theorem rationalParameter_X : rationalParameter.deriv RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, rationalParameter_algebraMap, Polynomial.derivative_X, map_one]

/-- The quotient rule in terms of the canonical numerator and denominator. -/
theorem rationalParameter_num_denom (f : RatFunc ℚ) :
    rationalParameter.deriv f = algebraMap _ _ (f.num.derivative*f.denom-f.num*f.denom.derivative) /
      (algebraMap _ _ f.denom)^2 := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, rationalParameter_algebraMap, map_sub, map_mul, div_eq_mul_inv, inv_pow]
  ring

end
end BinomialPowerSums.RelativePeriodAlgebra
