import BinomialPowerSums.AlternatingCubes
import BinomialPowerSums.RankOne
import BinomialPowerSums.IntegerLattice
import BinomialPowerSums.OrdinaryDenominators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Rational solutions, Apéry ratios, and denominator rates in rank one -/

namespace BinomialPowerSums

open Finset Filter Topology

/-- A fixed common denominator gives zero exponential denominator growth. -/
theorem denominator_rate_zero {N : ℕ} {u : ℕ → ℚ} {b : ℕ} (hb : 0 < b)
    (h : ∀ n ≥ N, (u n).den ∣ b) :
    Tendsto (fun n : ℕ => Real.log (commonDenominator u N n) / (n : ℝ)) atTop (𝓝 0) := by
  have hu (n : ℕ) : 0 < commonDenominator u N n := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun _ _ => Rat.den_nz _)
  have he (n : ℕ) : commonDenominator u N n ≤ b := Nat.le_of_dvd hb
    (Finset.lcm_dvd fun i hi => h i (mem_Icc.mp hi).1)
  apply squeeze_zero (fun n => div_nonneg (Real.log_nonneg (by exact_mod_cast hu n)) (Nat.cast_nonneg n))
    (fun n => div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hu n)
      (show (commonDenominator u N n : ℝ) ≤ (b : ℝ) by exact_mod_cast he n)) (Nat.cast_nonneg n))
  exact tendsto_const_div_atTop_nhds_zero_nat _

/-- The denominator growth theorem for every rational solution germ when `r=2`.
Both the ordinary and the alternating sequence are the same central binomial sequence. -/
theorem central_solution_denominator_rate {N : ℕ} {v : ℕ → ℚ} (h : CentralSolutionFrom N v) :
    Tendsto (fun n : ℕ => Real.log (commonDenominator v N n) / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨c,_,_,hc⟩ := central_rational_solution N v h
  exact denominator_rate_zero (Nat.pos_of_ne_zero c.den_nz) hc

/-- Tail solutions of the alternating cubic recurrence. -/
def CubicSolutionFrom (N : ℕ) (v : ℕ → ℚ) : Prop :=
  ∀ n ≥ N, ((n : ℚ)+1)^2 * v (n+1) = 3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2)*v n

/-- The normalized alternating cubic solution line has a unique rational scalar. -/
theorem cubic_solution_scalar {N : ℕ} {v : ℕ → ℚ} (hv : CubicSolutionFrom N v) :
    ∃! c : ℚ, ∀ n ≥ N, v n = c * (alternating 3 n : ℚ) := by
  let c : ℚ := v N / alternating 3 N
  have hnz : (alternating 3 N : ℚ) ≠ 0 := by exact_mod_cast (alternating_three_pos N).ne'
  have base : v N = c * (alternating 3 N : ℚ) := (div_mul_cancel₀ _ hnz).symm
  refine ⟨c, ?_, ?_⟩
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simpa using base
    | succ k ih =>
      let m := N+k
      have hle : N ≤ m := by dsimp [m]; omega
      have he : ((m : ℚ)+1)^2 * (alternating 3 (m+1) : ℚ) =
          3*(3*(m : ℚ)+1)*(3*(m : ℚ)+2)*(alternating 3 m : ℚ) := by exact_mod_cast alternating_three_step m
      have hn' : ((m : ℚ)+1)^2 ≠ 0 := by positivity
      change v (m+1) = c * (alternating 3 (m+1) : ℚ)
      apply mul_left_cancel₀ hn'
      have h := hv m hle
      rw [show v m = c * (alternating 3 m : ℚ) from ih hle] at h
      linear_combination h - c*he
  · intro d hd
    exact mul_right_cancel₀ hnz ((hd N le_rfl).symm.trans base)

/-- In the alternating cubic case, the Apéry limit of each rational solution
is rational, its denominator rate is zero, and integral tails are exactly
those whose scalar has denominator dividing six. -/
theorem alternating_cubic_arithmetic {N : ℕ} (hN : 0 < N) {v : ℕ → ℚ} (hv : CubicSolutionFrom N v) :
    ∃ c : ℚ, (∀ n ≥ N, v n = c * (alternating 3 n : ℚ)) ∧
      Tendsto (fun n => (v n : ℝ)/(alternating 3 n : ℝ)) atTop (𝓝 (c : ℝ)) ∧
      Tendsto (fun n : ℕ => Real.log (commonDenominator v N n) / (n : ℝ)) atTop (𝓝 0) ∧
      ((∀ n ≥ N, ∃ z : ℤ, v n = z) ↔ c.den ∣ 6) := by
  obtain ⟨c,hc,_⟩ := cubic_solution_scalar hv
  refine ⟨c,hc,?_,?_,?_⟩
  · apply Filter.Tendsto.congr' _ tendsto_const_nhds
    apply Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hz : (alternating 3 n : ℝ) ≠ 0 := by exact_mod_cast (alternating_three_pos n).ne'
    change (c : ℝ) = (v n : ℝ) / (alternating 3 n : ℝ)
    rw [hc n hn, Rat.cast_mul, Rat.cast_intCast, mul_div_cancel_right₀ _ hz]
  · apply denominator_rate_zero (Nat.pos_of_ne_zero c.den_nz)
    intro n hn
    rw [hc n hn]
    simpa using Rat.mul_den_dvd c (alternating 3 n : ℚ)
  · have he : latticeDenominator 3 = 6 := by decide
    rw [← he, ← alternating_integral_multiples (by decide : 2 ≤ 3) hN c]
    exact ⟨fun h n hn => hc n hn ▸ h n hn, fun h n hn => (hc n hn).symm ▸ h n hn⟩

end BinomialPowerSums
