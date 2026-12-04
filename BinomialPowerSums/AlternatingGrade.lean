import BinomialPowerSums.CompanionGrade
import BinomialPowerSums.SeedPositivity

/-! # Exact denominator grade for the alternating solutions -/

namespace BinomialPowerSums

open Companions Finset

/-- A rational combination of the alternating companions has grade twice the
largest index with nonzero coefficient in the recurrence range. -/
theorem alternating_companion_sum_exact_grade (r J : ℕ) (hr : 2*J+1 < r)
    (c : ℕ → ℚ) (hc : c J ≠ 0) :
    IsLeast {s | HasDenominatorGrade
      (fun n ↦ ∑ j ∈ range (J+1), c j * alternatingCompanion r j n) s} (2*J) := by
  refine ⟨alternating_companion_sum_grade r J c, ?_⟩
  intro s hs
  cases J with
  | zero => simp
  | succ k =>
    by_contra! h
    let t := 2*k+1
    have hst : s ≤ t := by dsimp [t]; omega
    have hlo := (alternating_companion_sum_grade r k c).mono (show 2*k ≤ t by omega)
    have hall := HasDenominatorGrade.mono hs hst
    simp only [sum_range_succ (n := k + 1)] at hall
    have htop := top_grade_le_of_combination hc hall hlo
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    have hb := grade_lower_bound_of_prime_denominators
      (alternatingCompanion_largePrime_den u (k+1) (by omega)) htop
    dsimp [t] at hb
    omega

theorem alternating_companion_germ_exact_grade (r J : ℕ) (hr : 2*J+1 < r)
    (c : ℕ → ℚ) (hc : c J ≠ 0) (v : ℕ → ℚ) {N : ℕ}
    (hv : ∀ n ≥ N, v n = ∑ j ∈ range (J+1), c j * alternatingCompanion r j n) :
    IsLeast {s | HasDenominatorGrade v s} (2*J) := by
  have h := alternating_companion_sum_exact_grade r J hr c hc
  exact ⟨grade_of_eventually_eq (fun n hn ↦ (hv n hn).symm) h.1,
    fun _ hs ↦ h.2 (grade_of_eventually_eq hv hs)⟩

end BinomialPowerSums
