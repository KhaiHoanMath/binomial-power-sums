import BinomialPowerSums.QuarticJetRecurrence
import BinomialPowerSums.PrimeJetAnalyticRing

/-! # Simultaneous analytic control of the two quartic rows

Both row recurrences have positive coefficients. A single bound on
the initial values therefore controls each row by the seed. The sharp
exponential rate of the seed leaves every derivative analytic across
the positive Dixon singularity.
-/

namespace BinomialPowerSums.QuarticJet

open PrimeJet CompanionJets Companions PowerSeries
open scoped PowerSeries LaurentSeries RatFunc NNReal
noncomputable section

private theorem step (i : ℕ) (hi : i < 2) (n : ℕ) :
    ((n:ℚ)+2)^3 * ordinaryCompanion 4 i (n+2) =
      2*(2*(n:ℚ)+3)*(3*(n:ℚ)^2+9*(n:ℚ)+7)*ordinaryCompanion 4 i (n+1) +
      4*((n:ℚ)+1)*(4*(n:ℚ)+3)*(4*(n:ℚ)+5)*ordinaryCompanion 4 i n := by
  rw [recurrence i hi n]
  ring

theorem row_bound (i : ℕ) (hi : i < 2) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ n, |ordinaryCompanion 4 i n| ≤ B*16^n := by
  let y := ordinaryCompanion 4 i
  let z := ordinaryCompanion 4 0
  let B := |y 0| + |y 1|
  have hb : 0 ≤ B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨B,hb,fun n ↦ ?_⟩
  have hm : |y n| ≤ B*z n := by
    induction n using Nat.twoStepInduction with
    | zero =>
      rw [show z 0 = 1 by simp [z],mul_one]
      exact le_add_of_nonneg_right (abs_nonneg _)
    | one =>
      rw [show z 1 = 2 by simp [z]]
      exact (le_add_of_nonneg_left (abs_nonneg (y 0))).trans (by linarith)
    | more n h₀ h₁ =>
      let A := 2*(2*(n:ℚ)+3)*(3*(n:ℚ)^2+9*(n:ℚ)+7)
      let C := 4*((n:ℚ)+1)*(4*(n:ℚ)+3)*(4*(n:ℚ)+5)
      have ha : 0 ≤ A := by unfold A; positivity
      have hc : 0 ≤ C := by unfold C; positivity
      have hw : 0 < ((n:ℚ)+2)^3 := by positivity
      apply le_of_mul_le_mul_left _ hw
      calc
        _ = |A*y (n+1) + C*y n| := by
          rw [← abs_of_pos hw, ← abs_mul]
          exact congrArg abs (step i hi n)
        _ ≤ |A * y (n+1)| + |C * y n| := abs_add_le _ _
        _ ≤ A * (B*z (n+1)) + C * (B*z n) := by
          rw [abs_mul A,abs_mul C,abs_of_nonneg ha,abs_of_nonneg hc]
          exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₀ hc)
        _ = _ := by
          have he : ((n:ℚ)+2)^3 * z (n+2) = A*z (n+1) + C*z n := step 0 (by decide) n
          rw [mul_left_comm (((n:ℚ)+2)^3) B, he]
          ring
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ hb)
  simp only [z, ordinaryCompanion_zero]
  exact_mod_cast (show ordinary 4 n ≤ 16^n from Dixon.ordinary_bound (by decide : 0 < 4) n)

theorem derivatives_analytic (i : ℕ) (hi : i < 2) (d : ℕ) :
    (derivative ℂ)^[d] (mk fun n ↦ (ordinaryCompanion 4 i n : ℂ)) ∈ analyticRing := by
  obtain ⟨B,hb,hm⟩ := row_bound i hi
  have hs := (summable_descFactorial_mul_geometric_of_norm_lt_one d
    (by norm_num : ‖(16/24:ℝ)‖ < 1)).mul_right ((B:ℝ)*16^d)
  apply Summable.of_norm
  refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
  intro n
  have hf : ‖(ordinaryCompanion 4 i (n+d) : ℂ)‖ ≤ (B:ℝ)*16^(n+d) := by
    rw [Complex.norm_ratCast]
    exact_mod_cast hm (n+d)
  simp only [coeff_iterate_derivative, coeff_mk, norm_mul, norm_pow,
    Complex.norm_natCast, Nat.add_descFactorial_eq_ascFactorial]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf
    (Nat.cast_nonneg _)) (pow_nonneg (norm_nonneg _) n))
  have hr0 : ‖(diskRadius:ℂ)‖ = (24:ℝ)⁻¹ := by norm_num [diskRadius]
  rw [hr0, pow_add, div_eq_mul_inv, mul_pow]
  exact le_of_eq (by ring)

end
end BinomialPowerSums.QuarticJet
