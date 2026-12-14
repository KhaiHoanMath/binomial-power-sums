module

public import BinomialPowerSums.SeedBesselBasisContinuation
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The formal parameter formula for the canonical Bessel solutions

The coefficient of parameter degree `a` in
`exp(t L) / ((1+t) ... (n+t))^r` is exactly the coefficient of
`x^n` of the normalized Bessel solution. The argument works entirely
with formal series: polynomial differentiation on the exponential
kernel becomes multiplication by the parameter.
-/

@[expose] public section

namespace BinomialPowerSums.SeedBesselParameterContinuation

open Polynomial SeedFactorialContinuation SeedBesselBasisContinuation
open scoped PowerSeries
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The exponential in the parameter `t`, with polynomial log variable
`L = Polynomial.X`. -/
def expLog : PowerSeries K[X] :=
  PowerSeries.rescale Polynomial.X (PowerSeries.exp K[X])

theorem coeff_expLog (a : ℕ) :
    PowerSeries.coeff a (expLog (K := K)) = dividedPower a := by
  rw [expLog, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    IsScalarTower.algebraMap_apply ℚ K K[X]]
  simp only [one_div, Polynomial.algebraMap_eq, dividedPower, smul_eq_C_mul,
    map_inv₀, map_natCast]
  ring

/-- Multiplication by `exp(t L)` embeds scalar parameter series into
parameter series with polynomial log coefficients. -/
def kernel (s : PowerSeries K) : PowerSeries K[X] :=
  expLog * PowerSeries.map Polynomial.C s

@[simp] theorem kernel_one : kernel (1 : PowerSeries K) = expLog := by
  simp [kernel]

theorem kernel_add (s t : PowerSeries K) : kernel (s + t) = kernel s + kernel t := by
  simp only [kernel, map_add, mul_add]

theorem kernel_C_mul (c : K) (s : PowerSeries K) :
    kernel (PowerSeries.C c * s) = PowerSeries.C (Polynomial.C c) * kernel s := by
  simp only [kernel, map_mul, PowerSeries.map_C]
  ring

theorem kernel_X_mul (s : PowerSeries K) :
    kernel (PowerSeries.X * s) = PowerSeries.X * kernel s := by
  simp only [kernel, map_mul, PowerSeries.map_X]
  ring

theorem derivative_expLog_coeff (a : ℕ) :
    derivative (PowerSeries.coeff a (expLog (K := K))) =
      PowerSeries.coeff a (PowerSeries.X * expLog) := by
  cases a with
  | zero => simp [coeff_expLog]
  | succ a =>
    rw [coeff_expLog, derivative_dividedPower_succ,
      PowerSeries.coeff_succ_X_mul, coeff_expLog]

/-- Logarithmic differentiation of the exponential kernel is exactly
multiplication by its formal parameter. -/
theorem derivative_kernel_coeff (s : PowerSeries K) (a : ℕ) :
    derivative (PowerSeries.coeff a (kernel s)) =
      PowerSeries.coeff a (kernel (PowerSeries.X * s)) := by
  rw [kernel_X_mul, kernel, ← mul_assoc]
  simp only [PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [derivative_mul, derivative_expLog_coeff]
  simp only [PowerSeries.coeff_map, derivative_C, mul_zero, add_zero,
    PowerSeries.coeff_mul]

theorem iterate_derivative_kernel_coeff (s : PowerSeries K) (a k : ℕ) :
    derivative^[k] (PowerSeries.coeff a (kernel s)) =
      PowerSeries.coeff a (kernel (PowerSeries.X ^ k * s)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_kernel_coeff,
      pow_succ', mul_assoc]

/-- Every polynomial in log differentiation acts by multiplication by
the same polynomial in the parameter. -/
theorem action_kernel_coeff (q : K[X]) (s : PowerSeries K) (a : ℕ) :
    action q (PowerSeries.coeff a (kernel s)) =
      PowerSeries.coeff a (kernel ((q : PowerSeries K) * s)) := by
  induction q using Polynomial.induction_on' with
  | add q t hq ht =>
    rw [action_add, Polynomial.coe_add, add_mul, kernel_add, map_add, hq, ht]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, action_mul, action_C, action_X_pow,
      iterate_derivative_kernel_coeff, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, mul_assoc, kernel_C_mul,
      PowerSeries.coeff_C_mul]
    simp only [smul_eq_C_mul]

/-- The Pochhammer denominator in the parameter formula. -/
def denominator (r n : ℕ) : PowerSeries K :=
  ((factorialPolynomial (K := K) n : K[X]) : PowerSeries K) ^ r

theorem denominator_constant_ne_zero (r n : ℕ) :
    PowerSeries.constantCoeff (denominator (K := K) r n) ≠ 0 := by
  rw [denominator, map_pow, Polynomial.constantCoeff_coe,
    coeff_zero_eq_eval_zero, factorialPolynomial_eval_zero]
  exact pow_ne_zero _ (by exact_mod_cast n.factorial_ne_zero)

/-- The explicit formal parameter formula for every coefficient of
every normalized logarithmic Bessel series. -/
theorem basisSeries_parameter_formula (r : ℕ) (ε : K) (a n : ℕ) :
    basisSeries r ε a n = ε ^ n • PowerSeries.coeff a
      (kernel ((denominator r n)⁻¹)) := by
  apply action_injective (factorialPolynomial n ^ r) (by
    rw [coeff_zero_eq_eval_zero, eval_pow, factorialPolynomial_eval_zero]
    exact pow_ne_zero _ (by exact_mod_cast n.factorial_ne_zero))
  change restore r (lift r ε (dividedPower a)) n = _
  rw [restore_lift, map_smul, action_kernel_coeff]
  rw [Polynomial.coe_pow]
  have hm := PowerSeries.mul_inv_cancel (denominator (K := K) r n)
    (denominator_constant_ne_zero r n)
  simp only [denominator] at hm ⊢
  rw [hm, kernel_one, coeff_expLog]

/-- Opposite parameter signs cancel the logarithmic exponentials
exactly. This is the formal source of the primitive companion rows. -/
theorem reflected_kernel_mul (s t : PowerSeries K) :
    PowerSeries.rescale (-1 : K[X]) (kernel s) * kernel t =
      PowerSeries.map Polynomial.C (PowerSeries.rescale (-1 : K) s * t) := by
  have he : PowerSeries.rescale (-1 : K[X]) (expLog (K := K)) * expLog = 1 := by
    rw [expLog, PowerSeries.rescale_rescale]
    have h := PowerSeries.exp_mul_exp_eq_exp_add (-Polynomial.X : K[X]) Polynomial.X
    simpa using h
  have hm : PowerSeries.rescale (-1 : K[X]) (PowerSeries.map Polynomial.C s) =
      PowerSeries.map Polynomial.C (PowerSeries.rescale (-1 : K) s) := by
    simpa only [map_neg, map_one] using PowerSeries.rescale_map Polynomial.C (-1 : K) s
  rw [kernel, map_mul, hm, kernel, map_mul]
  calc
    _ = (PowerSeries.rescale (-1 : K[X]) expLog * expLog) *
      (PowerSeries.map Polynomial.C (PowerSeries.rescale (-1 : K) s) *
        PowerSeries.map Polynomial.C t) := by ring
    _ = _ := by rw [he, one_mul]

end
end BinomialPowerSums.SeedBesselParameterContinuation
