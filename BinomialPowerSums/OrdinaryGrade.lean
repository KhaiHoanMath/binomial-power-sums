import BinomialPowerSums.CompanionGrade
import BinomialPowerSums.PrimePowers

/-! # Exact denominator grade of every ordinary companion combination -/

namespace BinomialPowerSums

open Companions Finset

/-- The denominator grade of any nonzero top coefficient is exactly twice its
index. No recurrence, independence, or analytic limit is assumed. This applies
also to the higher Taylor coefficients outside the recurrence basis. -/
theorem ordinary_companion_sum_exact_grade (r J : ℕ) (hr : 0 < r) (c : ℕ → ℚ) (hc : c J ≠ 0) :
    IsLeast {s | HasDenominatorGrade
      (fun n ↦ ∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) s} (2*J) := by
  refine ⟨ordinary_companion_sum_grade r J c, ?_⟩
  intro s hs
  cases J with
  | zero => simp
  | succ k =>
    by_contra! h
    let t := 2*k+1
    have hst : s ≤ t := by dsimp [t]; omega
    have hlo := (ordinary_companion_sum_grade r k c).mono (show 2*k ≤ t by omega)
    have hall := HasDenominatorGrade.mono hs hst
    simp only [sum_range_succ (n := k + 1)] at hall
    have htop := top_grade_le_of_combination hc hall hlo
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have hb := grade_lower_bound_of_prime_denominators
      (ordinaryCompanion_largePrime_den u (k+1)) htop
    dsimp [t] at hb
    omega

/-- The same grade for every rational representative of the corresponding germ. -/
theorem ordinary_companion_germ_exact_grade (r J : ℕ) (hr : 0 < r) (c : ℕ → ℚ) (hc : c J ≠ 0)
    (v : ℕ → ℚ) {N : ℕ}
    (hv : ∀ n ≥ N, v n = ∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) :
    IsLeast {s | HasDenominatorGrade v s} (2*J) := by
  have h := ordinary_companion_sum_exact_grade r J hr c hc
  exact ⟨grade_of_eventually_eq (fun n hn ↦ (hv n hn).symm) h.1,
    fun _ hs ↦ h.2 (grade_of_eventually_eq hv hs)⟩

end BinomialPowerSums
