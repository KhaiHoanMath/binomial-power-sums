import BinomialPowerSums.RowSummation
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite

/-! # Clearing the row-parameter denominators of a telescoper -/

namespace BinomialPowerSums.RowSummation

open Finset Filter Polynomial

/-- Rescaling the polynomial variable by a nonzero rational preserves nonvanishing. -/
theorem scale_ne_zero {P : ℚ[X]} (hP : P ≠ 0) {a : ℚ} (ha : a ≠ 0) :
    P.comp (C a * X) ≠ 0 := by
  intro h
  apply hP
  ext k
  have hc := congrArg (fun F : ℚ[X] => F.coeff k) h
  simpa only [comp_C_mul_X_coeff, coeff_zero, mul_eq_zero, pow_eq_zero_iff', ha, false_and,
    or_false] using hc

/-- A relation with coefficients rational in the half-row parameter and falling
factorials gives a nonzero relation with polynomial coefficients in `n`. -/
theorem uniform_clear_row_denominators {m q r : ℕ} (hq : 0 < q) (c : Fin (m+1) → RatFunc ℚ)
    (hc : ∃ i, c i ≠ 0) : ∃ P : Fin (m+1) → ℚ[X], (∃ i, P i ≠ 0) ∧
      ∀ u : ℕ → ℚ, (∀ᶠ n : ℕ in atTop, ∑ i, RatFunc.eval (RingHom.id ℚ) (((q*n : ℕ) : ℚ)/2) (c i) *
        ((q*n).descFactorial (q*i.val) : ℚ)^r * u (n-i.val) = 0) →
      ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n : ℚ) * u (n-i.val) = 0 := by
  classical
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  let A : ℚ[X] := C ((q : ℚ)/2)*X
  let D (i : Fin (m+1)) := (c i).denom.comp A
  let U (i : Fin (m+1)) := (c i).num.comp A
  let W (i : Fin (m+1)) := ((descPochhammer ℚ (q*i.val)).comp (C (q : ℚ)*X))^r
  let P (i : Fin (m+1)) := U i * (∏ j ∈ univ.erase i, D j) * W i
  have hD (i) : D i ≠ 0 := scale_ne_zero (c i).denom_ne_zero (div_ne_zero hq' (by norm_num))
  refine ⟨P, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := hc
    refine ⟨i, mul_ne_zero (mul_ne_zero ?_ (prod_ne_zero_iff.mpr fun j _ => hD j)) ?_⟩
    · exact scale_ne_zero (RatFunc.num_ne_zero hi) (div_ne_zero hq' (by norm_num))
    · exact pow_ne_zero _ (scale_ne_zero ((monic_descPochhammer ℚ _).ne_zero) hq')
  · intro u h
    have avail : ∀ᶠ n : ℕ in atTop, ∀ i, (D i).eval (n : ℚ) ≠ 0 := by
      apply Filter.eventually_all.2
      intro i
      exact atTop_le_cofinite (((Polynomial.finite_setOfPred_isRoot (hD i)).preimage
        (Nat.cast_injective (R := ℚ)).injOn).compl_mem_cofinite)
    filter_upwards [h, avail] with n hn hd
    have hA : A.eval (n : ℚ) = ((q*n : ℕ) : ℚ)/2 := by simp [A]; ring
    have hw (i) : (W i).eval (n : ℚ) = ((q*n).descFactorial (q*i.val) : ℚ)^r := by
      simp only [W, eval_pow, eval_comp, eval_mul, eval_C, eval_X, ← Nat.cast_mul,
        descPochhammer_eval_eq_descFactorial]
    have hclear (i) : (P i).eval (n : ℚ) = (∏ j, (D j).eval (n : ℚ)) *
        (RatFunc.eval (RingHom.id ℚ) (((q*n : ℕ) : ℚ)/2) (c i) * ((q*n).descFactorial (q*i.val) : ℚ)^r) := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
      simp only [P, eval_mul, eval_prod, hw, RatFunc.eval, eval₂_id]
      have hnum : (U i).eval (n : ℚ) = (c i).num.eval (((q*n : ℕ) : ℚ)/2) := by simp only [U, eval_comp, hA]
      have hden : (D i).eval (n : ℚ) = (c i).denom.eval (((q*n : ℕ) : ℚ)/2) := by simp only [D, eval_comp, hA]
      rw [← hnum, ← hden]
      field_simp [hd i]
    calc
      _ = (∏ j, (D j).eval (n : ℚ)) * ∑ i, RatFunc.eval (RingHom.id ℚ) (((q*n : ℕ) : ℚ)/2) (c i) *
          ((q*n).descFactorial (q*i.val) : ℚ)^r * u (n-i.val) := by
        simp only [Finset.mul_sum, hclear, mul_assoc]
      _ = 0 := by rw [hn, mul_zero]

/-- Clear the denominators in one specified sequence relation. -/
theorem clear_row_denominators {m q r : ℕ} (hq : 0 < q) (c : Fin (m+1) → RatFunc ℚ)
    (hc : ∃ i, c i ≠ 0) (u : ℕ → ℚ)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, RatFunc.eval (RingHom.id ℚ) (((q*n : ℕ) : ℚ)/2) (c i) *
      ((q*n).descFactorial (q*i.val) : ℚ)^r * u (n-i.val) = 0) :
    ∃ P : Fin (m+1) → ℚ[X], (∃ i, P i ≠ 0) ∧
      ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n : ℚ) * u (n-i.val) = 0 := by
  obtain ⟨P,hP,hu⟩ := uniform_clear_row_denominators (r := r) hq c hc
  exact ⟨P,hP,hu u h⟩

end BinomialPowerSums.RowSummation
