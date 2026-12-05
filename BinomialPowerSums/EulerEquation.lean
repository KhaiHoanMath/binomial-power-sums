import BinomialPowerSums.DifferentialEquation
import BinomialPowerSums.DifferentialWindows
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Differential order and normalized coefficient recurrences

Multiplication by a power of the series variable makes every differentiation
term triangular in its input coefficients. We remove the common initial
shift without losing any of the equations at small indices.
-/

namespace BinomialPowerSums.DifferentialBound

open Polynomial PowerSeries Finset DifferentialEquation

noncomputable section

/-- A nonzero homogeneous polynomial-coefficient differential equation of
order at most `μ`. Clearing denominators of rational differential coefficients
gives an equation of this form. -/
def HasOrderAtMost (μ : ℕ) (f : Series) : Prop :=
  ∃ T : List (ℚ[X] × ℕ), (∀ t ∈ T, t.2 ≤ μ) ∧
    (∃ g : Series, applyTerms T g ≠ 0) ∧ applyTerms T f = 0

private def Represents (μ : ℕ) (D : Series → Series) : Prop :=
  ∃ Q : ℕ → ℚ[X], (∃ W, ∀ i, W < i → Q i = 0) ∧ (∀ i, (Q i).natDegree ≤ μ) ∧
    ∀ f n, coeff n (PowerSeries.X^μ * D f) =
      ∑ i ∈ range (n+1), (Q i).eval ((n-i:ℕ):ℚ) * coeff (n-i) f

private theorem represents_zero (μ : ℕ) : Represents μ (fun _ => 0) :=
  ⟨fun _ => 0,⟨0,by simp⟩,by simp,by simp⟩

private theorem represents_add {μ : ℕ} {A B : Series → Series}
    (ha : Represents μ A) (hb : Represents μ B) : Represents μ (fun f => A f + B f) := by
  obtain ⟨P,⟨U,hU⟩,hP,hA⟩ := ha
  obtain ⟨Q,⟨V,hV⟩,hQ,hB⟩ := hb
  refine ⟨fun i => P i+Q i,⟨max U V,?_⟩,fun i => (natDegree_add_le ..).trans (max_le (hP i) (hQ i)),?_⟩
  · intro i hi
    simp [hU i ((le_max_left ..).trans_lt hi), hV i ((le_max_right ..).trans_lt hi)]
  · intro f n
    simp [mul_add,hA,hB,add_mul,Finset.sum_add_distrib]

private theorem represents_monomial (μ k l : ℕ) (a : ℚ) (hk : k ≤ μ) :
    Represents μ (fun f => ((Polynomial.monomial l a : ℚ[X]) : Series) *
      ((PowerSeries.derivative ℚ)^[k]) f) := by
  let s := μ-k+l
  let P := Polynomial.C a * descPochhammer ℚ k
  refine ⟨fun i => if i=s then P else 0,⟨s,fun i hi => if_neg (by omega)⟩,?_,?_⟩
  · intro i
    dsimp only
    split
    · exact (natDegree_mul_le ..).trans (by simpa [descPochhammer_natDegree] using hk)
    · simp
  · intro f n
    have hleft : PowerSeries.X^μ * (((Polynomial.monomial l a : ℚ[X]) : Series) *
        ((PowerSeries.derivative ℚ)^[k]) f) =
        PowerSeries.C a * (PowerSeries.X^(μ+l) * ((PowerSeries.derivative ℚ)^[k]) f) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow,Polynomial.coe_X,pow_add]
      ring
    rw [hleft, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hs : s ≤ n
    · rw [sum_eq_single s]
      · simp only [ite_true,P,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial]
        by_cases hh : μ+l ≤ n
        · rw [if_pos hh,PowerSeries.coeff_iterate_derivative]
          have he : n-s = (n-(μ+l))+k := by dsimp [s]; omega
          rw [he,Nat.add_descFactorial_eq_ascFactorial]
          ring
        · rw [if_neg hh,Nat.descFactorial_eq_zero_iff_lt.mpr (by dsimp [s] at *; omega)]
          simp
      · intro i _ hi
        simp [hi]
      · intro hh
        exact False.elim (hh (mem_range.mpr (by omega)))
    · rw [if_neg (by dsimp [s] at hs; omega),mul_zero]
      symm
      apply sum_eq_zero
      intro i hi
      have hne : i≠s := by have := mem_range.mp hi; omega
      simp [hne]

private theorem represents_term (μ k : ℕ) (P : ℚ[X]) (hk : k≤μ) :
    Represents μ (fun f => (P : Series) * ((PowerSeries.derivative ℚ)^[k]) f) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [Polynomial.coe_add,add_mul] using represents_add hp hq
  | monomial l a => exact represents_monomial μ k l a hk

private theorem represents_terms (μ : ℕ) (T : List (ℚ[X] × ℕ)) (hT : ∀ t ∈ T, t.2 ≤ μ) :
    Represents μ (applyTerms T) := by
  induction T with
  | nil => exact represents_zero μ
  | cons t T ih =>
    exact represents_add (represents_term μ t.2 t.1 (hT t List.mem_cons_self))
      (ih (fun v hv => hT v (List.mem_cons_of_mem _ hv)))

/-- A fixed nonzero polynomial differential operator has a normalized Euler
equation with exactly the same solutions, including the rows at the origin. -/
theorem eulerEquation_of_terms {μ : ℕ} (T : List (ℚ[X] × ℕ))
    (hT : ∀ t ∈ T, t.2 ≤ μ) (hn : ∃ g, applyTerms T g ≠ 0) :
    ∃ (m : ℕ) (P : Fin (m+1) → ℚ[X]), P 0 ≠ 0 ∧ (∀ i, (P i).natDegree ≤ μ) ∧
      ∀ u : ℕ → ℚ, applyTerms T (PowerSeries.mk u) = 0 ↔ EulerEquation P u := by
  classical
  obtain ⟨g,hg⟩ := hn
  obtain ⟨Q,⟨W,hW⟩,hdeg,hQ⟩ := represents_terms μ T hT
  have hx : ∃ i, Q i ≠ 0 := by
    by_contra! hall
    apply hg
    have hz : PowerSeries.X^μ * applyTerms T g = 0 := by
      ext n
      simpa [hall] using hQ g n
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
  let e := Nat.find hx
  have hne : Q e ≠ 0 := Nat.find_spec hx
  have he (i : ℕ) (hi : i<e) : Q i=0 := by
    by_contra hh
    exact (Nat.find_min hx hi) hh
  let P (i : Fin (W+1)) := (Q (e+i.val)).comp (Polynomial.X-Polynomial.C (i.val:ℚ))
  refine ⟨W,P,by simpa [P] using hne,?_,?_⟩
  · intro i
    exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_sub_le ..)).trans
      (by simpa using hdeg (e+i.val)))
  · intro u
    have row (n : ℕ) :
        (∑ i : Fin (W+1), if i.val ≤ n then (P i).eval (n : ℚ) * u (n-i.val) else 0) =
          PowerSeries.coeff (e+n) (PowerSeries.X^μ * applyTerms T (PowerSeries.mk u)) := by
      have hr := hQ (PowerSeries.mk u) (e+n)
      simp only [coeff_mk] at hr
      rw [show e+n+1 = e+(n+1) by omega,sum_range_add] at hr
      have hlow : ∑ x ∈ range e, (Q x).eval ((e+n-x:ℕ):ℚ) * u (e+n-x) = 0 :=
        sum_eq_zero (fun i hi => by simp [he i (mem_range.mp hi)])
      rw [hlow,zero_add] at hr
      simp only [Nat.add_sub_add_left] at hr
      let F (i : ℕ) := if i≤n then (Q (e+i)).eval ((n-i:ℕ):ℚ)*u (n-i) else 0
      have hsum : ∑ i ∈ range (W+1), F i = ∑ i ∈ range (n+1), F i := by
        by_cases hw : W≤n
        · exact sum_subset (range_subset_range.mpr (by omega)) (fun i _ hi => by
            have hw' : W < i := by simpa using hi
            simp [F,hW (e+i) (by omega)])
        · exact (sum_subset (range_subset_range.mpr (by omega)) (fun i _ hi => by
            have hn' : n < i := by simpa using hi
            simp [F,hn'.not_ge])).symm
      calc
        _ = ∑ i ∈ range (W+1), F i := by
          rw [← Fin.sum_univ_eq_sum_range]
          apply sum_congr rfl
          intro i _
          by_cases hi : i.val≤n
          · simp [F,P,hi,eval_comp,Nat.cast_sub hi]
          · simp [F,hi]
        _ = ∑ i ∈ range (n+1), F i := hsum
        _ = _ := by
          refine Eq.trans ?_ hr.symm
          apply sum_congr rfl
          intro i hi
          simp [F,show i≤n by have := mem_range.mp hi; omega]

    constructor
    · intro hu n
      rw [row, hu, mul_zero, map_zero]
    · intro hu
      have hz : PowerSeries.X^μ * applyTerms T (PowerSeries.mk u) = 0 := by
        ext n
        by_cases hn : n < e
        · rw [hQ, map_zero]
          apply sum_eq_zero
          intro i hi
          simp [he i (by have := mem_range.mp hi; omega)]
        · have hn' : e + (n-e) = n := by omega
          rw [← hn', ← row, map_zero]
          exact hu (n-e)
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)

/-- An equation of order at most `μ` gives an exact recurrence at every
nonnegative index. Its first coefficient is nonzero and each coefficient
polynomial has degree at most `μ`. -/
theorem eulerEquation_of_order {μ : ℕ} {u : ℕ → ℚ}
    (h : HasOrderAtMost μ (PowerSeries.mk u)) :
    ∃ (m : ℕ) (P : Fin (m+1) → ℚ[X]), P 0 ≠ 0 ∧
      (∀ i, (P i).natDegree ≤ μ) ∧ EulerEquation P u := by
  obtain ⟨T,hT,hn,hu⟩ := h
  obtain ⟨m,P,hP,hd,h⟩ := eulerEquation_of_terms T hT hn
  exact ⟨m,P,hP,hd,(h u).mp hu⟩

end
end BinomialPowerSums.DifferentialBound
