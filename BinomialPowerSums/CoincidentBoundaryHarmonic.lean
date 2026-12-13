import BinomialPowerSums.CoincidentBoundaryBounds
import BinomialPowerSums.CoincidentBinomialHarmonic

/-! # The actual harmonic quotient at the positive seed boundary

Summable domination gives convergence of the harmonic numerator.
The constant coefficient makes its boundary ratio strictly smaller
than log 2. These statements concern actual convergent series values;
they do not assert analytic continuation or nonextension.
-/

namespace BinomialPowerSums.Coincident.HarmonicRank
open Finset
noncomputable section

theorem raw_nonneg (r n : ℕ) : 0 ≤ raw r n := by
  unfold raw
  apply sum_nonneg
  intro k hk
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (harmonicWeight_nonneg (mem_range_succ_iff.mp hk))

private theorem boundary_term_nonneg (r n : ℕ) :
    0 ≤ (raw r n:ℝ)/((2:ℝ)^r)^n :=
  div_nonneg (by exact_mod_cast raw_nonneg r n) (by positivity)

theorem harmonic_boundary_term_lt (r n : ℕ) (hr : 1 ≤ r) :
    (raw r n:ℝ)/((2:ℝ)^r)^n <
      Real.log 2*((ordinary r n:ℝ)/((2:ℝ)^r)^n) := by
  have hp : (0:ℝ) < ordinary r n := by exact_mod_cast ordinary_pos r n
  have h := (div_lt_iff₀ hp).mp (raw_mean_lt_log_two r n hr)
  simpa only [mul_div_assoc] using
    div_lt_div_of_pos_right h (by positivity : (0:ℝ) < ((2:ℝ)^r)^n)

/-- The actual harmonic numerator converges at `2⁻ʳ` for every `r≥5`. -/
theorem harmonic_boundary_summable (r : ℕ) (hr : 5 ≤ r) :
    Summable (fun n : ℕ ↦ (raw r n:ℝ)/((2:ℝ)^r)^n) := by
  have h := (seed_boundary_summable r hr).mul_left (Real.log 2)
  exact h.of_nonneg_of_le (boundary_term_nonneg r)
    (fun n ↦ (harmonic_boundary_term_lt r n (by omega)).le)

theorem seed_boundary_sum_ge_one (r : ℕ) (hr : 5 ≤ r) :
    1 ≤ ∑' n : ℕ,(ordinary r n:ℝ)/((2:ℝ)^r)^n := by
  have h := (seed_boundary_summable r hr).le_tsum 0 (fun n _ ↦ by positivity)
  simpa only [ordinary_zero,Nat.cast_one,pow_zero,div_one] using h

/-- The actual boundary values satisfy the strict quotient inequality.
The proof uses summable domination and strictness at coefficient zero. -/
theorem harmonic_boundary_ratio_lt_log_two (r : ℕ) (hr : 5 ≤ r) :
    (∑' n : ℕ,(raw r n:ℝ)/((2:ℝ)^r)^n) /
      (∑' n : ℕ,(ordinary r n:ℝ)/((2:ℝ)^r)^n) < Real.log 2 := by
  have hp : 0 < ∑' n : ℕ,(ordinary r n:ℝ)/((2:ℝ)^r)^n :=
    lt_of_lt_of_le (by norm_num) (seed_boundary_sum_ge_one r hr)
  have h := Summable.tsum_lt_tsum
    (fun n ↦ (harmonic_boundary_term_lt r n (by omega)).le)
    (harmonic_boundary_term_lt r 0 (by omega))
    (harmonic_boundary_summable r hr)
    ((seed_boundary_summable r hr).mul_left (Real.log 2))
  rw [tsum_mul_left] at h
  exact (div_lt_iff₀ hp).mpr h

end
end BinomialPowerSums.Coincident.HarmonicRank
