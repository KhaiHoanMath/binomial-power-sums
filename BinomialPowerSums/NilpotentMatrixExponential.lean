import BinomialPowerSums.DifferentialFundamentalMatrix
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.LinearCombination

/-!
# Finite nilpotent exponentials in differential matrix systems

The finite exponential of a constant nilpotent matrix has its expected
derivative. A formal gauge times this exponential is a genuine
invertible logarithmic fundamental matrix, without convergence assumptions.
-/

namespace BinomialPowerSums.DifferentialMatrix
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {S n : Type*} [Field S] [CharZero S] [Differential S]
  [Fintype n] [DecidableEq n]

omit [CharZero S] [Fintype n] [DecidableEq n] in
theorem derivative_add (A B : Matrix n n S) :
    derivative (A+B) = derivative A + derivative B := by
  ext i j
  exact map_add Differential.deriv _ _

omit [CharZero S] [Fintype n] [DecidableEq n] in
theorem derivative_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix n n S) :
    derivative (∑ i ∈ s, f i) = ∑ i ∈ s, derivative (f i) := by
  ext i j
  simp only [derivative_apply,Matrix.sum_apply,map_sum]

omit [Fintype n] [DecidableEq n] in
theorem derivative_rat_smul (q : ℚ) (A : Matrix n n S) :
    derivative (q • A) = q • derivative A := by
  ext i j
  exact map_rat_smul Differential.deriv q (A i j)

omit [CharZero S] [Fintype n] [DecidableEq n] in
theorem derivative_smul (t : S) (A : Matrix n n S) :
    derivative (t • A) = t′ • A + t • derivative A := by
  ext i j
  simp only [derivative_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

omit [CharZero S] in
theorem powers_horizontal (N : Matrix n n S) (hN : derivative N = 0) (k : ℕ) :
    derivative (N^k) = 0 := by
  induction k with
  | zero => simp only [pow_zero,derivative_one]
  | succ k ih =>
    rw [pow_succ,derivative_mul,ih,hN,zero_mul,mul_zero,add_zero]

/-- Differentiation of a finite exponential of a constant nilpotent matrix. -/
theorem nilpotent_exp_derivative (N : Matrix n n S) (hN : derivative N = 0)
    (hn : IsNilpotent N) (t : S) :
    derivative (IsNilpotent.exp (t • N)) = t′ • (N * IsNilpotent.exp (t • N)) := by
  obtain ⟨q,hq⟩ := hn
  have htq : (t • N)^q = 0 := by rw [smul_pow,hq,smul_zero]
  have htq1 : (t • N)^(q+1) = 0 := by rw [pow_succ,htq,zero_mul]
  conv_lhs => rw [IsNilpotent.exp_eq_sum htq1]
  conv_rhs => rw [IsNilpotent.exp_eq_sum htq]
  rw [derivative_sum,Finset.sum_range_succ']
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul,
    derivative_one,add_zero]
  rw [Finset.mul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [derivative_rat_smul,smul_pow,derivative_smul,powers_horizontal N hN,
    smul_zero,add_zero,smul_pow]
  have hd : (t^(k+1))′ = ((k+1 : ℕ) : S)*t^k*t′ := by
    simpa only [Nat.add_sub_cancel,smul_eq_mul,nsmul_eq_mul,mul_assoc] using
      (Derivation.leibniz_pow Differential.deriv t (k+1))
  rw [hd,pow_succ']
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Rat.smul_def,Matrix.mul_smul,
    Matrix.mul_apply,Finset.mul_sum]
  rw [Nat.factorial_succ]
  push_cast
  have hk : (k+1 : S) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hf : (k.factorial : S) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

/-- The logarithmic exponential is invertible, without an analytic hypothesis. -/
def nilpotentExpUnit (N : Matrix n n S) (hn : IsNilpotent N) (t : S) :
    (Matrix n n S)ˣ :=
  (IsNilpotent.isUnit_exp (hn.smul t)).unit

omit [Differential S] in
theorem nilpotentExpUnit_val (N : Matrix n n S) (hn : IsNilpotent N) (t : S) :
    (nilpotentExpUnit N hn t : Matrix n n S) = IsNilpotent.exp (t • N) :=
  (IsNilpotent.isUnit_exp (hn.smul t)).unit_spec

/-- A residue gauge gives a fundamental system after adjoining a logarithm. -/
theorem gauge_mul_nilpotent_exp (B N : Matrix n n S) (hN : derivative N = 0)
    (hn : IsNilpotent N) (H : (Matrix n n S)ˣ) (x t : S) (ht : x*t′ = 1)
    (hH : x • derivative (H : Matrix n n S) =
      B*(H : Matrix n n S) - (H : Matrix n n S)*N) :
    x • derivative ((H * nilpotentExpUnit N hn t : (Matrix n n S)ˣ) : Matrix n n S) =
      B * ((H * nilpotentExpUnit N hn t : (Matrix n n S)ˣ) : Matrix n n S) := by
  simp only [Units.val_mul,nilpotentExpUnit_val]
  rw [derivative_mul,smul_add,← smul_mul_assoc,hH,nilpotent_exp_derivative N hN hn,
    ← mul_smul_comm,smul_smul,ht,one_smul,sub_mul]
  simp only [mul_assoc,sub_add_cancel]

end
end BinomialPowerSums.DifferentialMatrix
