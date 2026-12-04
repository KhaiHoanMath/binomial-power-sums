import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strict growth comparison for alternating seeds

With `s = r - 1`, clearing the powers of two converts the endpoint coefficient
in Lemma 8.3.1 into a sum of positive integers. The comparison below transfers
the equality at `s = 2j` to the strict inequality at every larger exponent.
-/

namespace BinomialPowerSums.SeedGrowth

open scoped BigOperators

/-- The numerator of the two outer terms after clearing `2^(2j)`. -/
def seedSum (s j : ℕ) : ℕ :=
  ∑ v ∈ Finset.range (2 * j + 1),
    2 ^ v * (s + v).choose v * (s + (2 * j - v)).choose (2 * j - v)

private theorem advance_choose (s v : ℕ) :
    (s + 1 + v).choose v * (s + 1) = (s + v).choose v * (s + v + 1) := by
  have h := (Nat.choose_mul_succ_eq (s + v) v).symm
  rw [show s + v + 1 - v = s + 1 by omega] at h
  simpa only [show s + v + 1 = s + 1 + v by omega] using h

private theorem factor_lt {s j v w : ℕ} (hs : 2 * j ≤ s) (hw : v + w = 2 * j) :
    (s + v + 1) * (s + w + 1) < 2 * (s + 1) * (s + j + 1) := by
  have hvw : v * w ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
  calc
    _ = (s + 1) ^ 2 + (s + 1) * (v + w) + v * w := by ring
    _ < (s + 1) ^ 2 + (s + 1) * (2 * j) + (s + 1) ^ 2 := by rw [hw]; nlinarith
    _ = _ := by ring

private theorem term_lt {s j v w : ℕ} (hs : 2 * j ≤ s) (hw : v + w = 2 * j) :
    2 ^ v * (s + 1 + v).choose v * (s + 1 + w).choose w * (s + 1) ^ 2 <
      2 ^ v * (s + v).choose v * (s + w).choose w * (2 * (s + 1) * (s + j + 1)) := by
  have hv : 0 < (s + v).choose v := Nat.choose_pos (by omega)
  have hw' : 0 < (s + w).choose w := Nat.choose_pos (by omega)
  calc
    _ = 2 ^ v * ((s + 1 + v).choose v * (s + 1)) *
        ((s + 1 + w).choose w * (s + 1)) := by ring
    _ = 2 ^ v * (s + v).choose v * (s + w).choose w *
        ((s + v + 1) * (s + w + 1)) := by rw [advance_choose, advance_choose]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (factor_lt hs hw) (by positivity)

private theorem seedSum_growth {s j : ℕ} (hs : 2 * j ≤ s) :
    seedSum (s + 1) j * (s + 1) ^ 2 <
      seedSum s j * (2 * (s + 1) * (s + j + 1)) := by
  unfold seedSum
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ ?_
  intro v hv
  apply term_lt hs
  have := Finset.mem_range.mp hv
  omega

theorem seedSum_step {s j : ℕ} (hs : 2 * j ≤ s)
    (h : seedSum s j ≤ 2 ^ (s + 2 * j) * (s + j).choose j) :
    seedSum (s + 1) j < 2 ^ (s + 1 + 2 * j) * (s + 1 + j).choose j := by
  apply Nat.lt_of_mul_lt_mul_right (a := (s + 1) ^ 2)
  calc
    _ < seedSum s j * (2 * (s + 1) * (s + j + 1)) := seedSum_growth hs
    _ ≤ (2 ^ (s + 2 * j) * (s + j).choose j) * (2 * (s + 1) * (s + j + 1)) :=
      Nat.mul_le_mul_right _ h
    _ = 2 ^ (s + 1 + 2 * j) * (s + 1 + j).choose j * (s + 1) ^ 2 := by
      rw [show s + 1 + 2 * j = (s + 2 * j) + 1 by omega, pow_succ]
      calc
        _ = 2 ^ (s + 2 * j) * 2 * (s + 1) *
            ((s + j).choose j * (s + j + 1)) := by ring
        _ = _ := by rw [← advance_choose]; ring

/-- A single bound at the borderline exponent suffices for positivity of all
the higher-exponent alternating seeds. -/
theorem seedSum_lt_of_base {s j : ℕ} (hs : 2 * j < s)
    (base : seedSum (2 * j) j ≤ 2 ^ (4 * j) * (3 * j).choose j) :
    seedSum s j < 2 ^ (s + 2 * j) * (s + j).choose j := by
  have hb : seedSum (2 * j) j ≤ 2 ^ (2 * j + 2 * j) * (2 * j + j).choose j := by
    simpa only [show 2 * j + 2 * j = 4 * j by omega,
      show 2 * j + j = 3 * j by omega] using base
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * j + 1 ≤ s by omega)
  clear hs
  induction k with
  | zero => simpa using seedSum_step (le_refl (2 * j)) hb
  | succ k ih => exact seedSum_step (s := 2 * j + 1 + k) (by omega) ih.le

end BinomialPowerSums.SeedGrowth
