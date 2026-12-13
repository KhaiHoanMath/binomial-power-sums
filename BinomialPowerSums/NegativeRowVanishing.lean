import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-! # Vanishing of the first nonzero coefficient at a negative row

In the proof of Proposition A.4 take the truncation of `W(k,u)` modulo
`u^r`. In `ℚ[k][u]` the indeterminate `k` is `C X` and `u` is `X`.
The negative-row equation gives `k^r ∣ (k-u)^r W` modulo `u^r`.
We deduce the precise lower bound at `k = 0` for the initial coefficient
in `u`. No estimates or analytic hypotheses enter this implication.
-/

namespace BinomialPowerSums.NegativeRow
open Polynomial Finset
noncomputable section

/-- An Euler operator killing a prescribed monomial. -/
def eliminate (i : ℕ) (P : ℚ[X]) : ℚ[X] :=
  X * derivative P - C (i : ℚ) * P

theorem coeff_eliminate (i j : ℕ) (P : ℚ[X]) :
    (eliminate i P).coeff j = ((j : ℚ) - i) * P.coeff j := by
  unfold eliminate
  rw [coeff_sub, coeff_C_mul]
  cases j with
  | zero => simp
  | succ j =>
    rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
    ring

private theorem eliminate_dvd {P : ℚ[X]} {r : ℕ} (i : ℕ)
    (hd : (X - 1)^(r+1) ∣ P) : (X - 1)^r ∣ eliminate i P := by
  obtain ⟨Q, rfl⟩ := hd
  rw [eliminate, derivative_mul, derivative_pow_succ, pow_succ]
  apply dvd_sub
  · apply dvd_mul_of_dvd_right
    exact dvd_add (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

/-- A nonzero polynomial with a root of multiplicity at least `r` at one
has strictly more than `r` terms. The proof removes one term at a time. -/
theorem sparse_multiplicity {P : ℚ[X]} {r : ℕ} (hp : P ≠ 0)
    (hd : (X - 1)^r ∣ P) : r < P.support.card := by
  induction r generalizing P with
  | zero =>
    apply card_pos.mpr
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    exact hp (by simpa [he] using P.as_sum_support)
  | succ r ih =>
    obtain ⟨i, hi⟩ : P.support.Nonempty := by
      by_contra h
      have he := not_nonempty_iff_eq_empty.mp h
      exact hp (by simpa [he] using P.as_sum_support)
    have hne : eliminate i P ≠ 0 := by
      intro hz
      have hu : P.support = {i} := by
        ext j
        rw [mem_singleton]
        refine ⟨fun hj => ?_, fun hj => hj.symm ▸ hi⟩
        have he := coeff_eliminate i j P
        rw [hz, coeff_zero] at he
        have hji := sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right (mem_support_iff.mp hj))
        exact_mod_cast hji
      obtain ⟨Q, hQ⟩ := hd
      have he : P.eval 1 = 0 := by
        rw [hQ, eval_mul, eval_pow, eval_sub, eval_X, eval_one, sub_self, zero_pow (by omega),
          zero_mul]
      have ht : P = monomial i (P.coeff i) := by simpa [hu] using P.as_sum_support
      rw [ht, eval_monomial, one_pow, mul_one] at he
      exact mem_support_iff.mp hi he
    have hsub : (eliminate i P).support ⊆ P.support.erase i := by
      intro j hj
      rw [mem_support_iff, coeff_eliminate] at hj
      refine mem_erase.mpr ⟨?_, mem_support_iff.mpr (right_ne_zero_of_mul hj)⟩
      intro h
      exact hj (by simp [h])
    have hk := (ih hne (eliminate_dvd i hd)).trans_le (card_le_card hsub)
    rw [card_erase_of_mem hi] at hk
    omega

/-- Total-degree part, with `u` set to one afterwards. -/
def slice (N : ℕ) (W : ℚ[X][X]) : ℚ[X] :=
  ∑ b ∈ range (N+1), monomial b ((W.coeff (N-b)).coeff b)

theorem coeff_slice (N b : ℕ) (W : ℚ[X][X]) :
    (slice N W).coeff b = if b ≤ N then (W.coeff (N-b)).coeff b else 0 := by
  unfold slice
  rw [finsetSum_coeff]
  simp [coeff_monomial]

theorem slice_step (N : ℕ) (W : ℚ[X][X]) :
    slice (N+1) ((C X - X) * W) = (X-1) * slice N W := by
  ext b
  rw [sub_mul, sub_mul, one_mul, coeff_sub, coeff_slice, coeff_slice]
  by_cases hb : b ≤ N
  · rw [if_pos hb, if_pos (show b ≤ N+1 by omega), coeff_sub, coeff_C_mul, coeff_sub,
      show N + 1 - b = N - b + 1 by omega, coeff_X_mul W]
    cases b with
    | zero => simp
    | succ b =>
      rw [coeff_X_mul, coeff_X_mul, coeff_slice, if_pos (show b ≤ N by omega),
        show N - (b+1) + 1 = N-b by omega]
  · rw [if_neg hb, sub_zero]
    obtain ⟨b, rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
    rw [coeff_X_mul, coeff_slice]
    by_cases he : b = N
    · subst b
      simp [coeff_sub, coeff_X_mul]
    · rw [if_neg (show ¬ b+1 ≤ N+1 by omega), if_neg (show ¬ b ≤ N by omega)]

theorem slice_mul_pow (N r : ℕ) (W : ℚ[X][X]) :
    slice (N+r) ((C X - X)^r * W) = (X-1)^r * slice N W := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, pow_succ', mul_assoc, slice_step, ih, pow_succ', mul_assoc]

/-- At negative rows the coefficients below `d` are zero, and the
coefficients of `(k-u)^r W` below `u^r` are divisible by `k^r`.
Hence the leading coefficient `W_d(k)` vanishes to order at least
`⌊(r-d)/2⌋` at zero. -/
theorem initial_coefficient {r d : ℕ} (W : ℚ[X][X])
    (hd : (X : ℚ[X][X])^d ∣ W)
    (hr : ∀ i < r, (X : ℚ[X])^r ∣ (((C X - X)^r * W).coeff i)) :
    X ^ ((r-d)/2) ∣ W.coeff d := by
  apply X_pow_dvd_iff.mpr
  intro b hb
  by_contra hne
  let V := (C X - X)^r * W
  let P := slice (d+b+r) V
  have hV : X^d ∣ V := dvd_mul_of_dvd_right hd _
  have hw : slice (d+b) W ≠ 0 := by
    intro hz
    have he := congrArg (fun p : ℚ[X] => p.coeff b) hz
    simp only [coeff_slice, if_pos (show b ≤ d+b by omega), Nat.add_sub_cancel,
      coeff_zero] at he
    exact hne he
  have he : P = (X-1)^r * slice (d+b) W := slice_mul_pow _ _ _
  have hp : P ≠ 0 := by
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ (by simpa using (monic_X_sub_C (1 : ℚ)).ne_zero)) hw
  have hs : P.support ⊆ range (d+b+1) ∪ Icc r (r+b) := by
    intro j hj
    change j ∈ (slice (d+b+r) V).support at hj
    rw [mem_support_iff, coeff_slice] at hj
    split at hj
    next hle =>
      rw [mem_union, mem_range, mem_Icc]
      by_cases h : j ≤ d+b
      · exact Or.inl (by omega)
      right
      constructor
      · by_contra! hjr
        exact hj (X_pow_dvd_iff.mp (hr (d+b+r-j) (by omega)) j hjr)
      · by_contra! hjr
        rw [X_pow_dvd_iff.mp hV (d+b+r-j) (by omega), coeff_zero] at hj
        exact hj rfl
    next => exact (hj rfl).elim
  have hlow := sparse_multiplicity hp (show (X-1)^r ∣ P from ⟨_, he⟩)
  have hu := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range, Nat.card_Icc] at hu
  omega

end
end BinomialPowerSums.NegativeRow
