import BinomialPowerSums.AlternatingDenominators
import BinomialPowerSums.AlternatingIntervals
import BinomialPowerSums.GermGrowth
import BinomialPowerSums.WindowError

/-! # Sharp common denominator estimates for alternating companion combinations -/

namespace BinomialPowerSums

open Finset Filter Topology Companions Asymptotics

/-- On any fixed tail, the prime and half-prime row indices give the two
primorials in the lower bound. The saving for primes above the end of the
tail gives the primorial quotient in the upper bound. -/
theorem alternating_primorial_bounds (s J N₀ : ℕ) (hJ : 0 < J) (hs : 2*J < s)
    (c : ℕ → ℚ) (hc : c J ≠ 0) :
    let D := commonDenominator (fun k ↦ ∑ j ∈ range (J+1), c j * alternatingCompanion (s+1) j k) N₀
    ∃ K B : ℕ, 0 < B ∧
      (∀ᶠ n in atTop, primorial n * primorial (2*n)^(2*J-1) ≤ D n * primorial K^(2*J)) ∧
      (∀ᶠ n in atTop, D n * primorial (2*n) ≤ B * Nat.lcmUpto (2*n)^(2*J) * primorial n) := by
  let U := fun k ↦ ∑ j ∈ range (J+1), c j * alternatingCompanion (s+1) j k
  let D := commonDenominator U N₀
  obtain ⟨K₀, hK⟩ := alternating_combination_prime_windows s J hs c hc
  obtain ⟨B,hB,hclear⟩ := alternating_commonDenominator_dvd (s+1) J c
  obtain ⟨C,hC⟩ := alternating_combination_upper_interval s J hJ c
  have hle (n k p e : ℕ) (h₀ : N₀ ≤ k) (hn : k ≤ n) (pp : p.Prime) (h : p^e ∣ (U k).den) :
      e ≤ (D n).factorization p :=
    (pp.pow_dvd_iff_le_factorization (commonDenominator_pos U N₀ n).ne').mp
      (h.trans (Finset.dvd_lcm (f := fun k ↦ (U k).den) (mem_Icc.mpr ⟨h₀, hn⟩)))
  refine ⟨K₀+2*N₀+2, B, hB, Filter.Eventually.of_forall fun n ↦ ?_, ?_⟩
  · apply lower_two_windows (by omega) (commonDenominator_pos U N₀ n).ne'
    · intro p pp hp hpn
      exact hle n p p _ (by omega) hpn pp (hK p (by omega) pp).1
    · intro p pp hp hnp hp2
      have hpodd := pp.odd_of_ne_two (by omega : p ≠ 2)
      obtain ⟨k,hk⟩ := hpodd
      exact hle n ((p+1)/2) p _ (by omega) (by omega) pp (hK p (by omega) pp).2
  · filter_upwards [eventually_gt_atTop C] with n hn
    exact upper_two_windows (by omega) (by omega) (commonDenominator_pos U N₀ n).ne'
      hB.ne' (hclear N₀ n) (fun p pp hnp _ ↦ hC p (by omega) pp N₀ n hnp)

/-- The square-root error estimate of the alternating common-denominator
growth theorem, expressed using Chebyshev's theta function. -/
theorem alternating_commonDenominator_log_estimate (s J N₀ : ℕ) (hJ : 0 < J) (hs : 2*J < s)
    (c : ℕ → ℚ) (hc : c J ≠ 0) :
    let D := commonDenominator (fun k ↦ ∑ j ∈ range (J+1), c j * alternatingCompanion (s+1) j k) N₀
    (fun n : ℕ ↦ Real.log (D n) - (((2*J:ℕ):ℝ)-1)*Chebyshev.theta ((2*n:ℕ):ℝ) -
      Chebyshev.theta (n:ℝ)) =O[atTop] (fun n : ℕ ↦ Real.sqrt (n:ℝ)) := by
  obtain ⟨K,B,hB,hlo,hhi⟩ := alternating_primorial_bounds s J N₀ hJ hs c hc
  simpa only [sub_add_eq_sub_sub] using estimate_of_two_windows _ (2*J) K B (by omega) hB
    (commonDenominator_pos _ N₀) hlo hhi

theorem alternating_growth_of_lcm_asymptotic
    (ht : Tendsto (fun n : ℕ ↦ Real.log (Nat.lcmUpto n) / n) atTop (𝓝 1))
    (s J N₀ : ℕ) (hJ : 0 < J) (hs : 2*J < s) (c : ℕ → ℚ) (hc : c J ≠ 0) :
    Tendsto (fun n : ℕ ↦ Real.log (commonDenominator
      (fun k ↦ ∑ j ∈ range (J+1), c j * alternatingCompanion (s+1) j k) N₀ n) / n)
      atTop (𝓝 (4*J-1 : ℝ)) := by
  obtain ⟨K,B,hB,hlo,hhi⟩ := alternating_primorial_bounds s J N₀ hJ hs c hc
  have h := growth_of_two_windows _ (2*J) K B (by omega) hB (commonDenominator_pos _ N₀) hlo hhi ht
  convert h using 3
  push_cast
  ring

end BinomialPowerSums
