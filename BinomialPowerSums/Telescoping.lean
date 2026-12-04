import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Reduction of the centered binomial telescoping problem

The coefficient field is the rational function field in the half-row index
`A = n/2`. Set `t = k - n/2`. Reflection interchanges `t` and `-t`, so it
suffices to retain the even coefficients. For the first-difference certificate
centered at a half-integer the two reflected terms come from the polynomial
`(t+A)^r (t-1/2)^j`.

For odd `j` in the ordinary case and even `j` in the alternating case, the
compressed even parts of these polynomials have one nonzero pivot in every
degree from the asserted width onward. Below the width we complete them by
monomials to a basis. Elimination against this basis yields a nontrivial
linear relation for any width-plus-one polynomial row factors.
-/

noncomputable section

namespace BinomialPowerSums.Telescoping

open Polynomial
open scoped BigOperators

abbrev K := RatFunc ℚ

/-- The rational indeterminate is half the row index. -/
abbrev halfRow : K := RatFunc.X

/-- One half of a reflected centered telescoping symbol. -/
def symbol (r j : ℕ) : Polynomial K :=
  (X + C halfRow)^r * (X - C (1/2 : K))^j

private theorem symbol_monic (r j : ℕ) : (symbol r j).Monic :=
  ((monic_X_add_C halfRow).pow r).mul ((monic_X_sub_C (1/2 : K)).pow j)

theorem symbol_degree (r j : ℕ) : (symbol r j).natDegree = r+j := by
  rw [symbol, natDegree_mul ((monic_X_add_C halfRow).pow r).ne_zero
    ((monic_X_sub_C (1/2:K)).pow j).ne_zero, natDegree_pow, natDegree_pow,
    natDegree_X_add_C, natDegree_X_sub_C, mul_one, mul_one]

theorem symbol_nextCoeff (r j : ℕ) :
    (symbol r j).nextCoeff = (r:K)*halfRow - (j:K)*(1/2) := by
  rw [symbol, ((monic_X_add_C halfRow).pow r).nextCoeff_mul
    ((monic_X_sub_C (1/2:K)).pow j), (monic_X_add_C halfRow).nextCoeff_pow,
    (monic_X_sub_C (1/2:K)).nextCoeff_pow, nextCoeff_X_add_C, nextCoeff_X_sub_C]
  simp [nsmul_eq_mul, sub_eq_add_neg]

theorem symbol_nextCoeff_ne_zero (r j : ℕ) (hr : 0 < r) : (symbol r j).nextCoeff ≠ 0 := by
  rw [symbol_nextCoeff]
  intro h
  have hr' : (r:K) ≠ 0 := by exact_mod_cast hr.ne'
  have hx : halfRow = RatFunc.C ((j:ℚ) / (2*(r:ℚ))) := by
    rw [map_div₀, map_mul, map_natCast, map_ofNat, map_natCast]
    field_simp [hr'] at h ⊢
    linear_combination h
  have he := congrArg RatFunc.intDegree hx
  rw [show halfRow = (RatFunc.X : K) from rfl, RatFunc.intDegree_X, RatFunc.intDegree_C] at he
  omega

/-- Use parity one for the ordinary sums and zero for alternating even rows. -/
def width (r parity : ℕ) : ℕ := (r+parity)/2

/-- Index of the certificate eliminating the compressed coefficient at `k`. -/
def certificateIndex (r parity k : ℕ) : ℕ := 2*k + (r+parity)%2 - r

theorem certificateIndex_spec {r parity k : ℕ} (hparity : parity ≤ 1)
    (hk : width r parity ≤ k) :
    r + certificateIndex r parity k = 2*k + (r+parity)%2 ∧
      certificateIndex r parity k % 2 = parity := by
  unfold width at hk
  unfold certificateIndex
  omega

/-- Keep the even coefficients of the symbol and relabel degree `2i` as `i`. -/
def pivot (r parity k : ℕ) : Polynomial K :=
  contract 2 (symbol r (certificateIndex r parity k))

theorem pivot_coeff_ne_zero {r parity k : ℕ} (hr : 0 < r)
    (hparity : parity ≤ 1) (hk : width r parity ≤ k) :
    (pivot r parity k).coeff k ≠ 0 := by
  let j := certificateIndex r parity k
  have hs := (certificateIndex_spec hparity hk).1
  change (contract 2 (symbol r j)).coeff k ≠ 0
  rw [coeff_contract (by decide : 2 ≠ 0)]
  have he : (symbol r j).natDegree = 2*k + (r+parity)%2 := (symbol_degree r j).trans hs
  rcases Nat.mod_two_eq_zero_or_one (r+parity) with h | h
  · have de : (symbol r j).natDegree = k*2 := by omega
    rw [← de]
    exact (leadingCoeff_ne_zero.mpr (symbol_monic r j).ne_zero)
  · have hd : 0 < (symbol r j).natDegree := by omega
    have he' : (symbol r j).natDegree-1 = k*2 := by omega
    rw [← he', ← nextCoeff_of_natDegree_pos hd]
    exact symbol_nextCoeff_ne_zero r j hr

theorem pivot_natDegree {r parity k : ℕ} (hr : 0 < r) (hparity : parity ≤ 1)
    (hk : width r parity ≤ k) : (pivot r parity k).natDegree = k := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (pivot_coeff_ne_zero hr hparity hk)
  apply natDegree_le_iff_coeff_eq_zero.2
  intro v hv
  simp only [pivot, coeff_contract (by decide : 2 ≠ 0)]
  apply coeff_eq_zero_of_natDegree_lt
  rw [symbol_degree, (certificateIndex_spec hparity hk).1]
  omega

/-- The low even powers followed by the centered telescope symbols form a
triangular sequence in the compressed variable. -/
def reductionSequence (r parity : ℕ) (hr : 0 < r) (hparity : parity ≤ 1) :
    Polynomial.Sequence K where
  elems' k := if k < width r parity then X^k else pivot r parity k
  degree_eq' k := by
    split_ifs with h
    · simp
    · have hk := Nat.le_of_not_gt h
      have hne : pivot r parity k ≠ 0 := by
        intro he
        exact pivot_coeff_ne_zero hr hparity hk (by rw [he]; simp)
      rw [degree_eq_natDegree hne, pivot_natDegree hr hparity hk]

/-- The `width+1` compressed row polynomials have a nonzero linear
combination in the finite span of the admissible telescope symbols. -/
theorem certificate_relation (r parity : ℕ) (hr : 0 < r) (hparity : parity ≤ 1)
    (F : Fin (width r parity + 1) → Polynomial K) :
    ∃ (c : Fin (width r parity + 1) → K) (d : ℕ →₀ K),
      (∃ i, c i ≠ 0) ∧ (∀ k < width r parity, d k = 0) ∧
      ∑ i, c i • contract 2 (F i) =
        d.sum (fun k a => a • pivot r parity k) := by
  let S := reductionSequence r parity hr hparity
  let B := S.basis (fun i => (leadingCoeff_ne_zero.mpr (S.ne_zero i)).isUnit)
  let V (i : Fin (width r parity+1)) (k : Fin (width r parity)) : K :=
    B.repr (contract 2 (F i)) k.val
  have hn : ¬ LinearIndependent K V := by
    intro hi
    have := hi.fintype_card_le_finrank
    simp at this
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hn
  let P := ∑ i, c i • contract 2 (F i)
  let d := B.repr P
  have hd (k : ℕ) (hk : k < width r parity) : d k = 0 := by
    have hv := congrFun hc ⟨k,hk⟩
    simpa [d, P, V, Finset.sum_apply] using hv
  refine ⟨c, d, ⟨i,hi⟩, hd, ?_⟩
  calc
    P = d.sum (fun k a => a • B k) := (B.linearCombination_repr P).symm
    _ = d.sum (fun k a => a • pivot r parity k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have h : ¬ k < width r parity := fun h => (Finsupp.mem_support_iff.1 hk) (hd k h)
      simp [B, S, reductionSequence, h]

end BinomialPowerSums.Telescoping
