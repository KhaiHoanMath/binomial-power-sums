import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.NormNum

/-! # Independence of the even centered Bernstein polynomials -/

namespace BinomialPowerSums.SignedBernstein

open Finset Polynomial

/-- Distinct orders of vanishing at one give linear independence of the
centered polynomials. Translating one to zero makes coefficient extraction
triangular in the index. -/
theorem coefficients_zero {r d : ℕ} (_hd : d+1<r) (c : ℕ→ℚ)
    (hz : (∑ h ∈ range (d/2+1), C (c (2*h))*(X+1)^(r-2*h)*(X-1)^(2*h) : ℚ[X]) = 0)
    (h : ℕ) (hh : 2*h≤d) : c (2*h)=0 := by
  have H := congrArg (fun p : ℚ[X] ↦ p.comp (X+1)) hz
  simp only [Polynomial.sum_comp,mul_comp,C_comp,pow_comp,add_comp,sub_comp,X_comp,one_comp,
    add_sub_cancel_right,zero_comp] at H
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff (2*h)) H
    simp only [finsetSum_coeff,coeff_zero,coeff_mul_X_pow'] at hc
    rw [sum_eq_single h] at hc
    · simp only [le_refl,if_true,Nat.sub_self,coeff_zero_eq_eval_zero,eval_mul,eval_C,
        eval_pow,eval_add,eval_X,eval_one,zero_add] at hc
      exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ (by norm_num))
    · intro j _ hj
      by_cases hle : j < h
      · simp [ih j hle (by omega)]
      · simp [show ¬2*j≤2*h by omega]
    · intro hbad
      exact False.elim (hbad (mem_range.mpr (by omega)))

end BinomialPowerSums.SignedBernstein
