import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic

/-!
# Binomial power sums

The ordinary sum `ordinary r n` is the sum of the `r`th powers in row `n` of
Pascal's triangle. The factor `(-1)^n` in `alternating r n` uses the paper's
normalization of the signed sum in row `2*n`.
-/

namespace BinomialPowerSums

open Finset

/-- The ordinary binomial power sum `Fᵣ(n)`. -/
def ordinary (r n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k ^ r

/-- The normalized alternating binomial power sum `Tᵣ(n)`. -/
def alternating (r n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * ∑ k ∈ range (2 * n + 1), (-1 : ℤ) ^ k * ((2 * n).choose k : ℤ) ^ r

@[simp] theorem ordinary_zero (r : ℕ) : ordinary r 0 = 1 := by simp [ordinary]

@[simp] theorem alternating_zero (r : ℕ) : alternating r 0 = 1 := by simp [alternating]

@[simp] theorem ordinary_at_one (r : ℕ) : ordinary r 1 = 2 := by
  simp [ordinary, sum_range_succ]

/-- The left endpoint `k = 0` already contributes one. -/
theorem ordinary_pos (r n : ℕ) : 0 < ordinary r n := by
  have h := single_le_sum (f := fun k => n.choose k ^ r)
    (fun k (_ : k ∈ range (n + 1)) => Nat.zero_le _) (mem_range.mpr (Nat.zero_lt_succ n))
  have hpos : 1 ≤ ordinary r n := by simpa [ordinary] using h
  omega

/-- The ordinary sum for exponent one. -/
theorem ordinary_one (n : ℕ) : ordinary 1 n = 2 ^ n := by
  simpa [ordinary] using Nat.sum_range_choose n

/-- Vandermonde's convolution at the middle of row `2*n`. -/
theorem ordinary_two (n : ℕ) : ordinary 2 n = n.centralBinom :=
  Nat.sum_range_choose_sq n

private theorem coeff_even_product (n : ℕ) :
    (((Polynomial.X + 1 : Polynomial ℤ) ^ (2*n)) *
      ((Polynomial.X + Polynomial.C (-1) : Polynomial ℤ) ^ (2*n))).coeff (2*n) =
    ∑ k ∈ range (2*n+1), (-1 : ℤ)^k * ((2*n).choose k : ℤ)^2 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ 2*n := Finset.mem_range_succ_iff.mp hk
  simp only [Polynomial.coeff_X_add_one_pow, Polynomial.coeff_X_add_C_pow]
  rw [Nat.choose_symm hk', Nat.sub_sub_self hk']
  ring

/-- Extracting the middle coefficient in `(X+1)^(2n) (X-1)^(2n) = (X²-1)^(2n)`
gives the signed analogue of Vandermonde's convolution. -/
theorem alternating_two (n : ℕ) : alternating 2 n = (n.centralBinom : ℤ) := by
  let p : Polynomial ℤ := Polynomial.X + Polynomial.C (-1)
  have hmul : (Polynomial.X + 1 : Polynomial ℤ) * p = Polynomial.expand ℤ 2 p := by
    simp [p, Polynomial.expand_X]
    ring
  have he : (((Polynomial.X + 1 : Polynomial ℤ) ^ (2*n)) * (p ^ (2*n))).coeff (2*n) =
      (-1 : ℤ)^n * (n.centralBinom : ℤ) := by
    rw [← mul_pow, hmul, ← map_pow, Polynomial.coeff_expand_mul' (by decide : 0 < 2)]
    dsimp [p]
    rw [Polynomial.coeff_X_add_C_pow]
    have hsub : 2*n-n = n := by omega
    rw [hsub]
    rfl
  change (-1 : ℤ)^n * (∑ k ∈ range (2*n+1), (-1 : ℤ)^k * ((2*n).choose k : ℤ)^2) = _
  rw [← coeff_even_product, he, ← mul_assoc, ← mul_pow]
  norm_num

/-- The order-one recurrence for `F₁`. -/
theorem ordinary_one_step (n : ℕ) : ordinary 1 (n + 1) = 2 * ordinary 1 n := by
  rw [ordinary_one, ordinary_one, pow_succ, Nat.mul_comm]

/-- The polynomial-coefficient recurrence for `F₂`. -/
theorem ordinary_two_step (n : ℕ) :
    (n + 1) * ordinary 2 (n + 1) = 2 * (2*n + 1) * ordinary 2 n := by
  simpa only [ordinary_two] using Nat.succ_mul_centralBinom_succ n

/-- The same recurrence governs `T₂`. -/
theorem alternating_two_step (n : ℕ) :
    (n + 1 : ℤ) * alternating 2 (n + 1) = 2 * (2*(n : ℤ) + 1) * alternating 2 n := by
  simp only [alternating_two]
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

end BinomialPowerSums
