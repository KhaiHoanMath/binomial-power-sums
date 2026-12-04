import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-! Evenizing a rational period integrand in the parameter and making the alternating
substitution `z = -q²` preserves rationality and regularity at the origin. -/

namespace BinomialPowerSums.EvenRationalPeriods

open Polynomial

variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K]

omit [IsDomain K] [CharZero K] in
private theorem coeff_reflect (f : K[X]) (n : ℕ) :
    (f.comp (-X)).coeff n = (-1:K)^n*f.coeff n := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [add_comp, coeff_add, hf,hg,mul_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      show (-X : K[X]) = C (-1) * X by simp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    simp only [coeff_C_mul, coeff_X_pow]
    split_ifs with h <;> simp_all [mul_comm]

private theorem expand_even (f : K[X]) (hf : f.comp (-X) = f) :
    expand K 2 (contract 2 f) = f := by
  ext n
  rw [coeff_expand (by norm_num : 0<2), coeff_contract (by norm_num : (2:ℕ)≠0)]
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · have hn : Odd n := Nat.odd_iff.mpr (by omega)
    have hh := coeff_reflect f n
    rw [hf, hn.neg_one_pow, neg_one_mul] at hh
    have hz : (2:K)*f.coeff n=0 := by linear_combination hh
    exact ((mul_eq_zero.mp hz).resolve_left (by norm_num)).symm

/-- The even average descends already over the coefficient ring. Consequently the
same polynomial pair can be specialized along every coefficient homomorphism. -/
theorem even_fraction_polynomials (p q₀ : K[X]) :
    ∃ A B : K[X],
      A.comp (-(X^2)) = p*q₀.comp (-X) + p.comp (-X)*q₀ ∧
      B.comp (-(X^2)) = C (2:K)*q₀*q₀.comp (-X) := by
  let a := p*q₀.comp (-X) + p.comp (-X)*q₀
  let b := C (2:K)*q₀*q₀.comp (-X)
  have ha : a.comp (-X) = a := by
    simp only [a, add_comp,mul_comp,comp_neg_X_comp_neg_X]; ring
  have hb : b.comp (-X) = b := by
    simp only [b, mul_comp, C_comp, comp_neg_X_comp_neg_X]; ring
  have h (f : K[X]) (hf : f.comp (-X) = f) :
      ((contract 2 f).comp (-X)).comp (-(X^2)) = f := by
    rw [comp_assoc, neg_comp, X_comp, neg_neg, ← expand_eq_comp_X_pow]
    exact expand_even f hf
  exact ⟨(contract 2 a).comp (-X), (contract 2 b).comp (-X), h a ha, h b hb⟩

/-- For `f(q)=p(q)/q₀(q)`, the even average descends to the rational parameter `-q²`.
The descended denominator is nonzero at zero whenever the original denominator is. -/
theorem even_rational_substitution {L : Type*} [Field L] [CharZero L] (p q₀ : L[X]) (h₀ : q₀.eval 0 ≠ 0) :
    ∃ A B : L[X], B.eval 0 ≠ 0 ∧ ∀ x : L, q₀.eval x ≠ 0 → q₀.eval (-x) ≠ 0 →
      ((p.eval x)/(q₀.eval x) + (p.eval (-x))/(q₀.eval (-x)))/2 =
        A.eval (-(x^2)) / B.eval (-(x^2)) := by
  obtain ⟨A,B,hA,hB⟩ := even_fraction_polynomials p q₀
  have he (x : L) := congrArg (eval x) hB
  refine ⟨A,B,?_,fun x hp hm ↦ ?_⟩
  · simpa [h₀] using (show (eval 0) (B.comp (-(X^2))) ≠ 0 by rw [hB]; simp [h₀])
  · have ha := congrArg (eval x) hA
    simp only [eval_comp,eval_neg,eval_pow,eval_X,eval_add,eval_mul] at ha
    have hb := he x
    simp only [eval_comp,eval_neg,eval_pow,eval_X,eval_mul,eval_C] at hb
    rw [ha,hb]
    field_simp

end BinomialPowerSums.EvenRationalPeriods
