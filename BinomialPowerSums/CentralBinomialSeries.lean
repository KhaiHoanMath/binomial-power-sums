import BinomialPowerSums.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-! # The central binomial series and its normalized quadratic equation -/

namespace BinomialPowerSums.CentralBinomialGeometry

open PowerSeries
open scoped PowerSeries
noncomputable section

/-- The branch of the central binomial function with constant term one. -/
def seed : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ (n.centralBinom : ℚ)

theorem seed_differential : (1 - 4 * X) * derivative ℚ seed = 2 * seed := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  simp only [map_sub]
  cases n with
  | zero => norm_num [seed, coeff_derivative, ← map_ofNat PowerSeries.C, coeff_C_mul,
      coeff_zero_X_mul, Nat.centralBinom, map_ofNat]
  | succ n =>
    rw [← map_ofNat PowerSeries.C 4, coeff_C_mul, coeff_succ_X_mul,
      ← map_ofNat PowerSeries.C 2, coeff_C_mul]
    simp only [coeff_derivative, seed, coeff_mk]
    have h : ((n+1:ℕ)+1 : ℚ) * (((n+1)+1).centralBinom : ℚ) =
        2*(2*((n+1:ℕ):ℚ)+1)*((n+1).centralBinom : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (n+1)
    push_cast at *
    linarith

/-- The quadratic equation in the ring of formal power series. -/
theorem seed_quadratic : (1 - 4 * X) * seed ^ 2 = 1 := by
  have d4 : derivative ℚ (4 : ℚ⟦X⟧) = 0 := (derivative ℚ).map_natCast 4
  apply PowerSeries.derivative.ext
  · simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      d4, derivative_X, smul_eq_mul, nsmul_eq_mul]
    linear_combination 2 * seed * seed_differential
  · simp [seed]

end
end BinomialPowerSums.CentralBinomialGeometry
