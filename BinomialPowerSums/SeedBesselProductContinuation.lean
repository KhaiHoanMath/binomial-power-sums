module

public import BinomialPowerSums.SeedBesselParameterContinuation
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Products and primitive combinations of the canonical Bessel series

This file uses the Cauchy product in the series variable, while keeping
polynomial coefficients in the logarithm. Primitive antidiagonal
combinations cancel the logarithmic exponentials. Their coefficients
are therefore given by one-variable formal parameter products, exactly
as in the companion construction.
-/

@[expose] public section

namespace BinomialPowerSums.SeedBesselProductContinuation

open Polynomial Finset SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselParameterContinuation
open scoped PowerSeries
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The Cauchy product in `x`; the multiplication inside each coefficient
is multiplication of polynomials in the formal logarithm. -/
def convolution (f g : LogSeries K) : LogSeries K :=
  fun n => ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2

omit [CharZero K] in
theorem logDerivative_convolution (f g : LogSeries K) :
    logDerivative (convolution f g) =
      convolution (logDerivative f) g + convolution f (logDerivative g) := by
  funext n
  simp only [logDerivative, convolution, map_sum, derivative_mul,
    Finset.sum_add_distrib, Pi.add_apply]

omit [CharZero K] in
theorem convolution_add_left (f g h : LogSeries K) :
    convolution (f + g) h = convolution f h + convolution g h := by
  funext n
  simp only [convolution, Pi.add_apply, add_mul, Finset.sum_add_distrib]

omit [CharZero K] in
theorem convolution_smul_left (c : K) (f g : LogSeries K) :
    convolution (c • f) g = c • convolution f g := by
  funext n
  simp only [convolution, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]

omit [CharZero K] in
theorem convolution_add_right (f g h : LogSeries K) :
    convolution f (g + h) = convolution f g + convolution f h := by
  funext n
  simp only [convolution, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [CharZero K] in
theorem convolution_smul_right (c : K) (f g : LogSeries K) :
    convolution f (c • g) = c • convolution f g := by
  funext n
  simp only [convolution, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]

/-- The image of the primitive tensor of degree `j` under multiplication
of the two canonical Bessel bases. -/
def primitive (r : ℕ) (ε : K) (j : ℕ) : LogSeries K :=
  ∑ ab ∈ Finset.antidiagonal j, (-1 : K) ^ ab.1 •
    convolution (basisSeries r 1 ab.1) (basisSeries r ε ab.2)

/-- The cancellation identity at one pair of series coefficients. -/
theorem primitive_pair (r : ℕ) (ε : K) (j m n : ℕ) :
    (∑ ab ∈ Finset.antidiagonal j, (-1 : K) ^ ab.1 •
      (basisSeries r 1 ab.1 m * basisSeries r ε ab.2 n)) =
    ε ^ n • Polynomial.C (PowerSeries.coeff j
      (PowerSeries.rescale (-1 : K) ((denominator r m)⁻¹) *
        (denominator r n)⁻¹)) := by
  have he := congrArg (PowerSeries.coeff j)
    (reflected_kernel_mul ((denominator (K := K) r m)⁻¹)
      ((denominator r n)⁻¹))
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_map] at he
  rw [← he]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ab _
  rw [basisSeries_parameter_formula, basisSeries_parameter_formula,
    one_pow, one_smul, PowerSeries.coeff_rescale]
  simp only [smul_eq_C_mul, map_pow, map_neg, map_one]
  ring

/-- The scalar coefficient of a primitive product after cancellation
of the logarithmic exponentials. -/
def primitiveCoefficient (r : ℕ) (ε : K) (j n : ℕ) : K :=
  ∑ ik ∈ Finset.antidiagonal n, ε ^ ik.2 * PowerSeries.coeff j
    (PowerSeries.rescale (-1 : K) ((denominator r ik.1)⁻¹) *
      (denominator r ik.2)⁻¹)

/-- Every primitive tensor product is log-free, with the exact formal
parameter coefficient shown in the manuscript. -/
theorem primitive_eq_constant (r : ℕ) (ε : K) (j n : ℕ) :
    primitive r ε j n = Polynomial.C (primitiveCoefficient r ε j n) := by
  simp only [primitive, Finset.sum_apply, Pi.smul_apply, convolution,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [primitive_pair]
  simp only [primitiveCoefficient, map_sum, map_mul, smul_eq_C_mul]

/-- Factorial restoration of the primitive products acts by the
ordinary scalar factorial on each coefficient. -/
theorem restore_primitive (r : ℕ) (ε : K) (j n : ℕ) :
    restore r (primitive r ε j) n =
      Polynomial.C ((n.factorial : K)^r * primitiveCoefficient r ε j n) := by
  rw [restore, primitive_eq_constant, action_constant,
    coeff_zero_eq_eval_zero, eval_pow, factorialPolynomial_eval_zero]

/-- The holomorphic Bessel vector has the usual reciprocal-factorial
coefficients in every exponent. -/
theorem basisSeries_zero_coefficient (r : ℕ) (ε : K) (n : ℕ) :
    basisSeries r ε 0 n = Polynomial.C (ε ^ n / (n.factorial : K) ^ r) := by
  rw [basisSeries_parameter_formula, kernel]
  have h : PowerSeries.constantCoeff (expLog (K := K)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expLog, dividedPower_zero]
  have hm : PowerSeries.constantCoeff
      (PowerSeries.map Polynomial.C ((denominator (K := K) r n)⁻¹)) =
      Polynomial.C (((n.factorial : K)^r)⁻¹) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      denominator, map_pow, Polynomial.constantCoeff_coe,
      coeff_zero_eq_eval_zero, factorialPolynomial_eval_zero]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, h, hm, one_mul]
  simp only [smul_eq_C_mul, ← map_mul, div_eq_mul_inv]

end
end BinomialPowerSums.SeedBesselProductContinuation
