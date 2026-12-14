import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Algebra.Rat

/-!
# The exact nilpotence bound for a finite exponential

If a residue has nilpotence exponent at most `q`, its unipotent
exponential has the same upper bound. This is the algebraic part of
passing from a nilpotent residue bound to a local monodromy bound.
-/

namespace BinomialPowerSums

noncomputable section
variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Factor the nonconstant part of a nilpotent exponential by its argument. -/
theorem nilpotent_exp_sub_one_factor (a : A) (q : ℕ) (ha : a^q = 0) :
    IsNilpotent.exp a - 1 =
      a * ∑ k ∈ Finset.range q, ((k+1).factorial : ℚ)⁻¹ • a^k := by
  have haq : a^(q+1) = 0 := by rw [pow_succ,ha,zero_mul]
  rw [IsNilpotent.exp_eq_sum haq,Finset.sum_range_succ']
  simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul,
    add_sub_cancel_right]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ',mul_smul_comm]

/-- Exponentiating a nilpotent endomorphism preserves its nilpotence bound. -/
theorem nilpotent_exp_sub_one_pow (a : A) (q : ℕ) (ha : a^q = 0) :
    (IsNilpotent.exp a - 1)^q = 0 := by
  rw [nilpotent_exp_sub_one_factor a q ha]
  have hc : Commute a (∑ k ∈ Finset.range q, ((k+1).factorial : ℚ)⁻¹ • a^k) := by
    apply Commute.sum_right
    intro k _
    exact (Commute.self_pow a k).smul_right _
  rw [hc.mul_pow,ha,zero_mul]

end
end BinomialPowerSums
