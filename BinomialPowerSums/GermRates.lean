import BinomialPowerSums.OrdinaryGrowth
import BinomialPowerSums.GermGrowth
import BinomialPowerSums.AlternatingGrowth

/-! # Denominator growth on eventual representatives -/

namespace BinomialPowerSums

open Finset Filter Topology Companions

/-- The ordinary rate holds for every rational representative and every choice of tail. -/
theorem ordinary_germ_denominator_growth (r J A : ℕ) (hr : 0 < r)
    (c : ℕ → ℚ) (hc : c J ≠ 0) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) :
    Tendsto (fun n : ℕ ↦ Real.log (commonDenominator u A n) / n) atTop (𝓝 (2*J : ℝ)) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hu
  exact commonDenominator_rate_of_same_germ 0 A _ (fun n hn ↦ (hL n hn).symm)
    (ordinary_denominator_growth r J 0 hr c hc)

/-- The positive-index alternating rate is independent of all finite changes. -/
theorem alternating_germ_denominator_growth (s J A : ℕ) (hJ : 0 < J) (hs : 2*J < s)
    (c : ℕ → ℚ) (hc : c J ≠ 0) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * alternatingCompanion (s+1) j n) :
    Tendsto (fun n : ℕ ↦ Real.log (commonDenominator u A n) / n) atTop (𝓝 (4*J-1 : ℝ)) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hu
  exact commonDenominator_rate_of_same_germ 0 A _ (fun n hn ↦ (hL n hn).symm)
    (alternating_denominator_growth s J 0 hJ hs c hc)

/-- Uniformly bounded common denominators have zero logarithmic rate. -/
theorem zero_rate_of_bounded_commonDenominators (u : ℕ → ℚ) (A B : ℕ)
    (h : ∀ n, commonDenominator u A n ≤ B) :
    Tendsto (fun n : ℕ ↦ Real.log (commonDenominator u A n) / n) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ Real.log B / (n : ℝ)) atTop (𝓝 0))
  · filter_upwards with n
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast commonDenominator_pos u A n))
      (Nat.cast_nonneg n)
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    apply Real.log_le_log
    · exact_mod_cast commonDenominator_pos u A n
    · exact_mod_cast h n

/-- A rational multiple of the alternating sum has zero rate, including after any
finite change of its coefficients. -/
theorem alternating_degree_zero_germ_growth (r A : ℕ) (c : ℚ) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = c * alternatingCompanion r 0 n) :
    Tendsto (fun n : ℕ ↦ Real.log (commonDenominator u A n) / n) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hu
  apply commonDenominator_rate_of_same_germ 0 A 0 (fun n hn ↦ (hL n hn).symm)
  obtain ⟨B,hB,h⟩ := alternating_commonDenominator_dvd r 0 (fun _ ↦ c)
  apply zero_rate_of_bounded_commonDenominators _ _ B
  intro n
  apply Nat.le_of_dvd hB
  simpa using h 0 n

end BinomialPowerSums
