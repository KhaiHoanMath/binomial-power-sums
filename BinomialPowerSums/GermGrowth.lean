import BinomialPowerSums.PrimeAsymptotics

/-! # Independence of denominator growth from the rational representative -/

namespace BinomialPowerSums

open Finset Filter Topology Real

theorem commonDenominator_pos (u : ℕ → ℚ) (A n : ℕ) : 0 < commonDenominator u A n :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun _ _ ↦ Rat.den_nz _))

private theorem commonDenominator_compare {u v : ℕ → ℚ} {L : ℕ} (A B : ℕ)
    (h : ∀ n ≥ L, u n = v n) : ∃ C : ℕ, 0 < C ∧ ∀ n,
      commonDenominator u A n ∣ C * commonDenominator v B n := by
  let S := range (max L B)
  let C := S.lcm (fun n ↦ (u n).den)
  refine ⟨C, Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun _ _ ↦ Rat.den_nz _)),
    fun n ↦ Finset.lcm_dvd fun k hk ↦ ?_⟩
  by_cases hs : k < max L B
  · exact (Finset.dvd_lcm (f := fun i ↦ (u i).den) (mem_range.mpr hs)).trans (dvd_mul_right C _)
  · rw [h k (by omega)]
    exact (Finset.dvd_lcm (f := fun i ↦ (v i).den)
      (mem_Icc.mpr ⟨by omega, (mem_Icc.mp hk).2⟩ : k ∈ Icc B n)).trans (dvd_mul_left _ C)

/-- A logarithmic denominator growth rate measured from any fixed start is
invariant under finitely many rational changes, including a change of start. -/
theorem commonDenominator_rate_of_same_germ {u v : ℕ → ℚ} {L : ℕ} (A B : ℕ) (s : ℝ)
    (h : ∀ n ≥ L, u n = v n)
    (hu : Tendsto (fun n : ℕ ↦ Real.log (commonDenominator u A n) / n) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ Real.log (commonDenominator v B n) / n) atTop (𝓝 s) := by
  obtain ⟨C, hC, h₁⟩ := commonDenominator_compare A B h
  obtain ⟨D, hD, h₂⟩ := commonDenominator_compare B A (fun n hn ↦ (h n hn).symm)
  have hconst (x : ℝ) : Tendsto (fun n : ℕ ↦ x / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hu.sub (hconst (Real.log C)))
    (by simpa using hu.add (hconst (Real.log D)))
  · filter_upwards with n
    have hu' := commonDenominator_pos u A n
    have hv' := commonDenominator_pos v B n
    have hle : Real.log (commonDenominator u A n) ≤ Real.log ((C : ℝ) * commonDenominator v B n) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hC hv') (h₁ n)
    rw [Real.log_mul (by positivity) (by positivity)] at hle
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  · filter_upwards with n
    have hu' := commonDenominator_pos u A n
    have hv' := commonDenominator_pos v B n
    have hle : Real.log (commonDenominator v B n) ≤ Real.log ((D : ℝ) * commonDenominator u A n) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hD hu') (h₂ n)
    rw [Real.log_mul (by positivity) (by positivity)] at hle
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

end BinomialPowerSums
