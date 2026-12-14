module

public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Tactic.NoncommRing

/-! # Exact unipotent block bounds for the finite exponential

For a nilpotent endomorphism `N`, the elements `N` and `exp(N)-1` have
exactly the same vanishing powers.  The proof factors the second as `N`
times a commuting unit.  It applies to noncommutative rational algebras,
and hence to matrices over any characteristic-zero field.
-/

@[expose] public section

noncomputable section

namespace BinomialPowerSums.NilpotentExponentialBlocks

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- The truncated factor `(exp(N)-1)/N`, defined without division by `N`. -/
def factor (N : R) (d : ℕ) : R :=
  ∑ i ∈ Finset.range (d + 1), ((i + 1).factorial : ℚ)⁻¹ • N ^ i

theorem commute_factor (N : R) (d : ℕ) : Commute N (factor N d) := by
  change N * (∑ i ∈ Finset.range (d + 1), ((i + 1).factorial : ℚ)⁻¹ • N ^ i) =
    (∑ i ∈ Finset.range (d + 1), ((i + 1).factorial : ℚ)⁻¹ • N ^ i) * N
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← pow_succ, ← pow_succ']

/-- The factor is a unit because its constant term is one and its other terms are nilpotent. -/
theorem factor_isUnit {N : R} (hN : IsNilpotent N) (d : ℕ) : IsUnit (factor N d) := by
  have hn : IsNilpotent (factor N d - 1) := by
    rw [factor, Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero,
      one_smul, add_sub_cancel_right]
    apply Commute.isNilpotent_sum fun i _ =>
      IsNilpotent.smul (IsNilpotent.pow_of_pos hN (Nat.succ_ne_zero i)) _
    simp [Nat.factorial_ne_zero]
  simpa only [sub_add_cancel] using hn.isUnit_add_one

/-- Exact factorization with no cancellation of the nilpotent element. -/
theorem exp_sub_one_eq {N : R} {d : ℕ} (hN : N ^ (d + 1) = 0) :
    IsNilpotent.exp N - 1 = N * factor N d := by
  have hnext : N ^ (d + 2) = 0 := by rw [pow_succ, hN, zero_mul]
  rw [IsNilpotent.exp_eq_sum hnext, Finset.sum_range_succ', factor, Finset.mul_sum]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, one_smul, add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ', mul_smul_comm]

/-- Nilpotence bounds, including their sharpness, survive the finite exponential. -/
theorem exp_sub_one_pow_eq_zero_iff {N : R} (hN : IsNilpotent N) (q : ℕ) :
    (IsNilpotent.exp N - 1) ^ q = 0 ↔ N ^ q = 0 := by
  obtain ⟨d, hd⟩ := hN
  have hnext : N ^ (d + 1) = 0 := by rw [pow_succ, hd, zero_mul]
  rw [exp_sub_one_eq hnext, (commute_factor N d).mul_pow]
  exact ((factor_isUnit ⟨d, hd⟩ d).pow q).mul_left_eq_zero

/-- A nonzero top of a nilpotent block remains nonzero for the unipotent variation. -/
theorem exp_sub_one_pow_ne_zero_iff {N : R} (hN : IsNilpotent N) (q : ℕ) :
    (IsNilpotent.exp N - 1) ^ q ≠ 0 ↔ N ^ q ≠ 0 :=
  not_congr (exp_sub_one_pow_eq_zero_iff hN q)

/-- Every individual vector represented by right multiplication has the
same nilpotent length for the residue and for the unipotent variation. -/
theorem exp_sub_one_pow_mul_eq_zero_iff {N : R} (hN : IsNilpotent N)
    (q : ℕ) (c : R) :
    (IsNilpotent.exp N - 1) ^ q * c = 0 ↔ N ^ q * c = 0 := by
  obtain ⟨d, hd⟩ := hN
  have hnext : N ^ (d + 1) = 0 := by rw [pow_succ, hd, zero_mul]
  rw [exp_sub_one_eq hnext, (commute_factor N d).mul_pow,
    ((commute_factor N d).pow_pow q q).eq, mul_assoc]
  exact ((factor_isUnit ⟨d, hd⟩ d).pow q).mul_right_eq_zero

end BinomialPowerSums.NilpotentExponentialBlocks
