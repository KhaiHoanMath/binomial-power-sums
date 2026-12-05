import BinomialPowerSums.EulerEquation
import Mathlib.RingTheory.LaurentSeries

/-! # Homogeneous differential equations over the rational function field

Rational coefficient equations are interpreted in the field of formal Laurent
series. Clearing a common denominator preserves the order and nontriviality.
-/

namespace BinomialPowerSums.DifferentialBound

open Polynomial Finset DifferentialEquation
open scoped LaurentSeries nonZeroDivisors RatFunc HahnSeries PowerSeries

noncomputable section

/-- Annihilation by the given rational-function coefficients, interpreted in
the Laurent series field so poles at the origin are allowed. -/
def RationalOperatorAnnihilates {μ : ℕ} (R : Fin (μ+1) → RatFunc ℚ) (f : Series) : Prop :=
  ∑ i, (R i : LaurentSeries ℚ) *
    ((((PowerSeries.derivative ℚ)^[i.val]) f : Series) : LaurentSeries ℚ) = 0

/-- The actual rational-function relation among the first `μ+1` derivatives,
with equality in the Laurent series field and a nonzero coefficient vector. -/
def HasRationalOrderAtMost (μ : ℕ) (f : Series) : Prop :=
  ∃ R : Fin (μ+1) → RatFunc ℚ, (∃ i, R i ≠ 0) ∧
    ∑ i, (R i : LaurentSeries ℚ) * ((((PowerSeries.derivative ℚ)^[i.val]) f : Series) : LaurentSeries ℚ) = 0

private theorem bounded_terms (μ : ℕ) (P : Fin (μ+1) → ℚ[X]) (S : Finset (Fin (μ+1))) :
    ∃ T : List (ℚ[X] × ℕ), (∀ t ∈ T, t.2 ≤ μ) ∧
      ∀ f, applyTerms T f = ∑ i ∈ S, (P i:Series)*((PowerSeries.derivative ℚ)^[i.val]) f := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp [applyTerms]⟩
  | @insert i S hi ih =>
    obtain ⟨T,hT,h⟩ := ih
    refine ⟨(P i,i.val)::T,?_,fun f => by simp [applyTerms,hi,h]⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.le_of_lt_succ i.isLt
    · exact hT t ht

private theorem iter_deriv_monomial (k n : ℕ) :
    ((PowerSeries.derivative ℚ)^[k]) (PowerSeries.X^n : Series) =
      PowerSeries.C (n.descFactorial k : ℚ) * PowerSeries.X^(n-k) := by
  have he (P : ℚ[X]) (j : ℕ) : ((PowerSeries.derivative ℚ)^[j]) (P:Series) =
      ((Polynomial.derivative^[j] P : ℚ[X]) : Series) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,PowerSeries.derivative_coe,Function.iterate_succ_apply']
  simpa only [Polynomial.coe_pow,Polynomial.coe_X,Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.coe_mul,Polynomial.coe_C] using he (X^n) k

private theorem nonzero_action {μ : ℕ} (P : Fin (μ+1) → ℚ[X]) (hn : ∃ i, P i ≠ 0) :
    ∃ f : Series, ∑ i, (P i:Series) * ((PowerSeries.derivative ℚ)^[i.val]) f ≠ 0 := by
  classical
  let S := univ.filter (fun i => P i ≠ 0)
  obtain ⟨i,hi⟩ := hn
  have hne : S.Nonempty := ⟨i,by simpa [S] using hi⟩
  let t := S.min' hne
  have ht : P t ≠ 0 := (mem_filter.mp (S.min'_mem hne)).2
  refine ⟨PowerSeries.X^t.val,?_⟩
  rw [sum_eq_single t]
  · rw [iter_deriv_monomial,Nat.sub_self,pow_zero,mul_one,Nat.descFactorial_self]
    apply mul_ne_zero (Polynomial.coe_eq_zero_iff.not.mpr ht)
    exact (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr (by positivity)
  · intro j _ hj
    by_cases hjt : j<t
    · have hz : P j = 0 := by
        by_contra h
        exact hjt.not_ge (S.min'_le j (by simpa [S] using h))
      simp [hz]
    · have hlt : t.val < j.val := (show t < j from lt_of_le_of_ne (le_of_not_gt hjt) (Ne.symm hj))
      simp [iter_deriv_monomial,Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  · simp

/-- One common denominator clears a fixed rational differential operator and
preserves its entire solution space. -/
private theorem clear_rational_operator {μ : ℕ} (R : Fin (μ+1) → RatFunc ℚ)
    (hn : ∃ i, R i ≠ 0) :
    ∃ T : List (ℚ[X] × ℕ), (∀ t ∈ T, t.2 ≤ μ) ∧ (∃ g, applyTerms T g ≠ 0) ∧
      ∀ f, RationalOperatorAnnihilates R f ↔ applyTerms T f = 0 := by
  classical
  obtain ⟨i,hi⟩ := hn
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℚ[X]) R
  choose P hP using hb
  let φ := algebraMap ℚ[X] (RatFunc ℚ)
  let ψ := algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
  have he j : φ (P j) = φ b.val * R j := by simpa [φ,Algebra.smul_def] using hP j
  have hbn : φ b.val ≠ 0 := (map_ne_zero_iff φ (RatFunc.algebraMap_injective ℚ)).mpr
    (nonZeroDivisors.ne_zero b.property)
  have hiP : P i ≠ 0 := fun hz => (mul_ne_zero hbn hi) (by rw [← he,hz,map_zero])
  obtain ⟨T,hT,hterms⟩ := bounded_terms μ P univ
  obtain ⟨g,hg⟩ := nonzero_action P ⟨i,hiP⟩
  refine ⟨T,hT,⟨g, by rwa [hterms]⟩,fun f ↦ ?_⟩
  have hc j : (HahnSeries.ofPowerSeries ℤ ℚ) (P j : Series) = ψ (φ (P j)) :=
    RatFunc.coe_coe (P j)
  have hclear : (HahnSeries.ofPowerSeries ℤ ℚ) (applyTerms T f) =
      ψ (φ b.val) * ∑ j, (R j : LaurentSeries ℚ) *
        ((((PowerSeries.derivative ℚ)^[j.val]) f : Series) : LaurentSeries ℚ) := by
    rw [hterms, map_sum]
    simp only [map_mul,hc,he,mul_assoc,← Finset.mul_sum]
    rfl
  have hnonzero : ψ (φ b.val) ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr hbn
  constructor
  · intro h
    apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
    rw [map_zero, hclear, h, mul_zero]
  · intro h
    rw [h, map_zero] at hclear
    exact (mul_eq_zero.mp hclear.symm).resolve_left hnonzero

/-- Clearing denominators of a nonzero rational-function differential
equation gives a nonzero polynomial differential operator of the same
order bound, even when some coefficients have poles at the origin. -/
theorem HasRationalOrderAtMost.to_polynomial {μ : ℕ} {f : Series}
    (h : HasRationalOrderAtMost μ f) : HasOrderAtMost μ f := by
  obtain ⟨R,hn,hf⟩ := h
  obtain ⟨T,hT,hg,h⟩ := clear_rational_operator R hn
  exact ⟨T,hT,hg,(h f).mp hf⟩

/-- A fixed nonzero rational differential operator has one normalized Euler
equation valid for all its Taylor-series solutions, on every row. -/
theorem eulerEquation_of_rational_operator {μ : ℕ} (R : Fin (μ+1) → RatFunc ℚ)
    (hn : ∃ i, R i ≠ 0) :
    ∃ (m : ℕ) (P : Fin (m+1) → ℚ[X]), P 0 ≠ 0 ∧ (∀ i, (P i).natDegree ≤ μ) ∧
      ∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔ EulerEquation P u := by
  obtain ⟨T,hT,hg,hR⟩ := clear_rational_operator R hn
  obtain ⟨m,P,hP,hd,h⟩ := eulerEquation_of_terms T hT hg
  exact ⟨m,P,hP,hd,fun u ↦ (hR _).trans (h u)⟩

/-- Direct extraction of the initial coefficient equation from a rational
differential equation on a formal generating series. -/
theorem eulerEquation_of_rational_order {μ : ℕ} {u : ℕ → ℚ}
    (h : HasRationalOrderAtMost μ (PowerSeries.mk u)) :
    ∃ (m : ℕ) (P : Fin (m+1) → ℚ[X]), P 0 ≠ 0 ∧
      (∀ i, (P i).natDegree ≤ μ) ∧ EulerEquation P u :=
  eulerEquation_of_order h.to_polynomial

end
end BinomialPowerSums.DifferentialBound
