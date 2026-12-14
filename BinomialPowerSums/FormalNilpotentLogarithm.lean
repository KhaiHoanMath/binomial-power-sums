module

public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.NoncommRing

/-! # The polynomial exponential of a nilpotent residue

The finite polynomial `exp(N L)` is an invertible fundamental matrix for
the constant-residue equation.  Translation of the formal logarithm by
one acts on its right by the actual finite exponential `exp(N)`.
The coefficient algebra is allowed to be noncommutative.
-/

@[expose] public section

noncomputable section

namespace BinomialPowerSums.FormalNilpotentLogarithm

open Polynomial

variable {R : Type*} [Ring R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- The exponent `N L` is nilpotent whenever `N` is. -/
theorem logarithm_nilpotent {N : R} (hN : IsNilpotent N) :
    IsNilpotent (C N * X : R[X]) :=
  (commute_X (C N)).symm.isNilpotent_mul_right (hN.map C)

/-- The finite matrix exponential, with a formal logarithm as variable. -/
def exponential (N : R) : R[X] := IsNilpotent.exp (C N * X)

/-- Coefficients are the expected divided powers, in every degree. -/
theorem coeff_exponential {N : R} (hN : IsNilpotent N) (n : ℕ) :
    (exponential N).coeff n = (n.factorial : ℚ)⁻¹ • N ^ n := by
  obtain ⟨q, hq⟩ := hN
  have hp : (C N * X : R[X]) ^ q = 0 := by
    rw [(commute_X (C N)).symm.mul_pow, ← map_pow, hq, map_zero, zero_mul]
  rw [exponential, IsNilpotent.exp_eq_sum hp, finsetSum_coeff]
  simp only [coeff_smul, (commute_X (C N)).symm.mul_pow, ← map_pow,
    coeff_C_mul_X_pow]
  by_cases hn : n < q
  · simp [hn]
  · have hzero : N ^ n = 0 := pow_eq_zero_of_le (Nat.le_of_not_gt hn) hq
    simp [hn, hzero]

@[simp] theorem coeff_zero_exponential {N : R} (hN : IsNilpotent N) :
    (exponential N).coeff 0 = 1 := by
  simp [coeff_exponential hN]

/-- The finite polynomial exponential is a unit, including over a matrix ring. -/
theorem exponential_isUnit {N : R} (hN : IsNilpotent N) : IsUnit (exponential N) :=
  IsNilpotent.isUnit_exp (logarithm_nilpotent hN)

private theorem factorial_step (n : ℕ) :
    ((n + 1).factorial : ℚ)⁻¹ * (n + 1 : ℚ) = (n.factorial : ℚ)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev]
  rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

/-- The polynomial exponential solves the constant-residue differential equation. -/
theorem derivative_exponential {N : R} (hN : IsNilpotent N) :
    derivative (exponential N) = C N * exponential N := by
  apply Polynomial.ext
  intro n
  rw [coeff_derivative, coeff_exponential hN, coeff_C_mul, coeff_exponential hN]
  rw [pow_succ']
  have hmul (a : ℚ) (X : R) : (a • X) * (n + 1 : R) =
      (a * (n + 1 : ℚ)) • X := by
    conv_lhs => rw [← Nat.cast_add_one]
    conv_rhs => rw [← Nat.cast_add_one]
    rw [smul_mul_assoc, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  rw [hmul, factorial_step, mul_smul_comm]

/-- Translation `L ↦ L+1` as a ring homomorphism, also over noncommutative rings. -/
def translation : R[X] →+* R[X] :=
  eval₂RingHom' C (X + 1)
    (fun a => (commute_X (C a)).symm.add_right (Commute.one_right (C a)))

omit [Algebra ℚ R] in
@[simp] theorem translation_C (a : R) : translation (C a) = C a := by
  simp [translation]

omit [Algebra ℚ R] in
@[simp] theorem translation_X : translation (X : R[X]) = X + 1 := by
  simp [translation]

/-- Formal logarithm translation has monodromy matrix `exp N`. -/
theorem translation_exponential {N : R} (hN : IsNilpotent N) :
    translation (exponential N) = exponential N * C (IsNilpotent.exp N) := by
  have hc : Commute (C N * X : R[X]) (C N) := by
    change (C N * X) * C N = C N * (C N * X)
    rw [mul_assoc, (commute_X (C N)).eq, ← mul_assoc]
  rw [exponential, IsNilpotent.map_exp (logarithm_nilpotent hN), map_mul,
    translation_C, translation_X, mul_add, mul_one,
    IsNilpotent.exp_add_of_commute hc (logarithm_nilpotent hN) (hN.map C),
    ← IsNilpotent.map_exp hN C]

end BinomialPowerSums.FormalNilpotentLogarithm
