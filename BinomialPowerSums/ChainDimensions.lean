import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-! # Truncated Jordan chains

For a chain of length `2*r - 1 - 2*j`, the image of the r-th power of
the lowering map has dimension `r - 1 - 2*j`, with truncated subtraction.
The symmetric square keeps only even indices. The same sums occur in
the degree calculation for the two families of cofactors.
-/

namespace BinomialPowerSums.ChainDimensions

open Finset

/-- The positive parts of the chain lengths after applying the r-th power. -/
def lengths (r stride n : ℕ) : ℕ :=
  ∑ i ∈ range n, (r - 1 - stride * i)

private theorem lengths_step (r s n : ℕ) :
    lengths (r + s) s (n + 1) = lengths r s n + (r + s - 1) := by
  unfold lengths
  rw [sum_range_succ']
  simp only [Nat.mul_zero, Nat.sub_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The tensor square contribution, including all indices. -/
theorem alternating (r n : ℕ) (hn : r ≤ 2 * n + 1) :
    lengths r 2 n = r ^ 2 / 4 := by
  induction n generalizing r with
  | zero =>
    have hr : r = 0 ∨ r = 1 := by omega
    rcases hr with rfl | rfl <;> simp [lengths]
  | succ n ih =>
    match r with
    | 0 => simp [lengths]
    | 1 => simp [lengths]
    | r + 2 =>
      rw [lengths_step, ih r (by omega),
        show (r + 2)^2 = r^2 + 4 * (r + 1) by ring]
      omega

/-- The symmetric square contribution, indexed by half the even index. -/
theorem ordinary (r n : ℕ) (hn : r ≤ 4 * n + 1) :
    lengths r 4 n = (r + 1) ^ 2 / 8 := by
  induction n generalizing r with
  | zero =>
    have hr : r = 0 ∨ r = 1 := by omega
    rcases hr with rfl | rfl <;> simp [lengths]
  | succ n ih =>
    match r with
    | 0 => simp [lengths]
    | 1 => simp [lengths]
    | 2 =>
      rw [show lengths 2 4 (n+1) = 1 by simp [lengths, sum_range_succ', Nat.mul_add]]
      decide
    | 3 =>
      rw [show lengths 3 4 (n+1) = 2 by simp [lengths, sum_range_succ', Nat.mul_add]]
      decide
    | r + 4 =>
      rw [lengths_step, ih r (by omega),
        show (r + 4 + 1)^2 = (r + 1)^2 + 8 * (r + 3) by ring]
      omega

private theorem even_lengths (r n : ℕ) :
    (∑ i ∈ range n, if Even i then r - 1 - 2*i else 0) =
    lengths r 4 ((n + 1)/2) := by
  induction n with
  | zero => simp [lengths]
  | succ n ih =>
    rw [sum_range_succ, ih]
    split
    next hn =>
      rw [Nat.even_iff] at hn
      rw [show (n + 1 + 1)/2 = (n + 1)/2 + 1 by omega]
      unfold lengths
      rw [sum_range_succ, show 4*((n + 1)/2) = 2*n by omega]
    next hn =>
      rw [Nat.even_iff] at hn
      rw [show (n + 1 + 1)/2 = (n + 1)/2 by omega, add_zero]

theorem tensor_sum (r : ℕ) :
    (∑ j : Fin r, (2*r - 1 - 2*j.val - r)) = r^2/4 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => 2*r - 1 - 2*j - r)]
  refine Eq.trans ?_ (alternating r r (by omega))
  apply sum_congr rfl
  intro i _
  omega

theorem symmetric_sum (r : ℕ) :
    (∑ j : Fin r, if Even j.val then (2*r - 1 - 2*j.val - r) else 0) =
      (r+1)^2/8 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if Even j then 2*r - 1 - 2*j - r else 0)]
  refine Eq.trans ?_ ((even_lengths r r).trans (ordinary r _ (by omega)))
  apply sum_congr rfl
  intro i _
  split <;> omega

end BinomialPowerSums.ChainDimensions
