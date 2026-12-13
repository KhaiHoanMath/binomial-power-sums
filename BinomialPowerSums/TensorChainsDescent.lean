import BinomialPowerSums.SeedOrder
import BinomialPowerSums.LeastDifferentialOrder

/-! # Descent through the substitution `z = -x²`

The Euler equation normalized at shift zero contains all its initial rows.
Restricting to even rows preserves its nonzero indicial polynomial after
the change of argument `n ↦ 2 n`. To turn the result back into a differential
equation, we keep track of the orders of the polynomial differential terms
in the Euler construction.
-/

namespace BinomialPowerSums.DifferentialBound

open Filter Finset Polynomial DifferentialEquation
open scoped PowerSeries
noncomputable section

/-- Realization of a coefficient formula by terms of bounded derivative order. -/
private def Realizes (d : ℕ) (F : Series → ℕ → ℚ) : Prop :=
  ∃ T : List (ℚ[X] × ℕ), (∀ t ∈ T, t.2 ≤ d) ∧
    ∀ f n, PowerSeries.coeff n (applyTerms T f) = F f n

private theorem append_eq (A B : List (ℚ[X] × ℕ)) (f : Series) :
    applyTerms (A ++ B) f = applyTerms A f + applyTerms B f := by
  induction A with
  | nil => simp [applyTerms]
  | cons t A ih =>
    obtain ⟨P,k⟩ := t
    simp [applyTerms, ih, add_assoc]

private theorem realizes_sum {d : ℕ} {ι : Type*} (I : Finset ι) (F : ι → Series → ℕ → ℚ)
    (h : ∀ i ∈ I, Realizes d (F i)) :
    Realizes d (fun f n ↦ ∑ i ∈ I, F i f n) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp [applyTerms]⟩
  | @insert i I hi ih =>
    obtain ⟨A,hA,hA'⟩ := h i (mem_insert_self ..)
    obtain ⟨B,hB,hB'⟩ := ih (fun j hj ↦ h j (mem_insert_of_mem hj))
    refine ⟨A ++ B, ?_, ?_⟩
    · intro t ht
      exact (List.mem_append.mp ht).elim (hA t) (hB t)
    · intro f n
      simp only [append_eq, map_add, hA', hB', sum_insert hi]

/-- Product rule for one Euler derivative. -/
private def eulerTerms : List (ℚ[X] × ℕ) → List (ℚ[X] × ℕ)
  | [] => []
  | (P,k) :: T => (X * P.derivative, k) :: (X * P, k+1) :: eulerTerms T

private theorem eulerTerms_le {d : ℕ} (T : List (ℚ[X] × ℕ)) (h : ∀ t ∈ T, t.2 ≤ d) :
    ∀ t ∈ eulerTerms T, t.2 ≤ d+1 := by
  induction T with
  | nil => simp [eulerTerms]
  | cons t T ih =>
    obtain ⟨P,k⟩ := t
    have hk : k ≤ d := h _ List.mem_cons_self
    intro t ht
    simp only [eulerTerms, List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · exact hk.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ hk
    · exact ih (fun _ hs ↦ h _ (List.mem_cons_of_mem _ hs)) _ ht

private theorem eulerTerms_apply (T : List (ℚ[X] × ℕ)) (f : Series) :
    applyTerms (eulerTerms T) f = AperyConstants.euler (applyTerms T f) := by
  induction T with
  | nil => simp [eulerTerms, applyTerms, AperyConstants.euler]
  | cons t T ih =>
    obtain ⟨P,k⟩ := t
    simp only [eulerTerms, applyTerms, ih, AperyConstants.euler, Polynomial.coe_mul,
      Polynomial.coe_X, map_add, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_coe,
      Function.iterate_succ_apply']
    ring

private theorem realizes_power (s k : ℕ) (a : ℚ) :
    Realizes k (fun f n ↦ a * (n : ℚ)^k * PowerSeries.coeff n (PowerSeries.X^s * f)) := by
  induction k with
  | zero =>
    refine ⟨[(C a * X^s, 0)], by simp, ?_⟩
    intro f n
    simp [applyTerms, mul_assoc, PowerSeries.coeff_C_mul]
  | succ k ih =>
    obtain ⟨T,hT,he⟩ := ih
    refine ⟨eulerTerms T, eulerTerms_le T hT, ?_⟩
    intro f n
    simp only [eulerTerms_apply, AperyConstants.coeff_euler, he, pow_succ]
    ring

private theorem realizes_polynomial {d : ℕ} (s : ℕ) (P : ℚ[X]) (hd : P.natDegree ≤ d) :
    Realizes d (fun f n ↦ P.eval (n : ℚ) * PowerSeries.coeff n (PowerSeries.X^s * f)) := by
  simp only [eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  apply realizes_sum
  intro k hk
  have hkd := (le_natDegree_of_mem_supp _ hk).trans hd
  obtain ⟨T,hT,he⟩ := realizes_power s k (P.coeff k)
  exact ⟨T, fun t ht ↦ (hT t ht).trans hkd, he⟩

/-- An Euler equation valid at every index bounds the rational differential
order by the largest coefficient degree. -/
theorem EulerEquation.rational_order {m d : ℕ} {P : Fin (m+1) → ℚ[X]} {u : ℕ → ℚ}
    (hu : EulerEquation P u) (hp : P 0 ≠ 0) (hd : ∀ i, (P i).natDegree ≤ d) :
    HasRationalOrderAtMost d (PowerSeries.mk u) := by
  have hr := realizes_sum (d := d) univ
    (fun (i : Fin (m+1)) f n ↦ (P i).eval (n : ℚ) *
      PowerSeries.coeff n (PowerSeries.X^i.val * f))
    (fun i _ ↦ realizes_polynomial _ _ (hd i))
  obtain ⟨T,hT,he⟩ := hr
  apply HasOrderAtMost.to_rational
  refine ⟨T,hT,?_,?_⟩
  · have hreg : ∀ᶠ n : ℕ in atTop, (P 0).eval (n:ℚ) ≠ 0 :=
      atTop_le_cofinite ((finite_setOfPred_isRoot hp).preimage Nat.cast_injective.injOn).compl_mem_cofinite
    obtain ⟨n,hn⟩ := hreg.exists
    refine ⟨PowerSeries.X^n, fun hz ↦ hn ?_⟩
    have h := congrArg (PowerSeries.coeff n) hz
    simp only [he, map_zero] at h
    rw [sum_eq_single (0 : Fin (m+1))] at h
    · simpa using h
    · intro j _ hj
      have hj' : j.val ≠ 0 := by exact fun he' ↦ hj (Fin.ext he')
      rw [← pow_add, PowerSeries.coeff_X_pow]
      split <;> first | omega | exact mul_zero _
    · simp
  · ext n
    rw [he, map_zero]
    refine Eq.trans (sum_congr rfl ?_) (hu n)
    intro i _
    rw [PowerSeries.coeff_X_pow_mul']
    split <;> simp

end
end BinomialPowerSums.DifferentialBound

namespace BinomialPowerSums.DifferentialBound

open Finset Polynomial
noncomputable section

/-- Coefficients of `f(-x²)` when `u` is the coefficient sequence of `f`. -/
def signedPullback (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  if Even n then (-1 : ℚ)^(n/2) * u (n/2) else 0

variable {m : ℕ}

private def twice (j : Fin (m/2+1)) : Fin (m+1) := ⟨2*j.val, by omega⟩

private def evenPolynomial (P : Fin (m+1) → ℚ[X]) (j : Fin (m/2+1)) : ℚ[X] :=
  C ((-1 : ℚ)^j.val) * (P (twice j)).comp (C 2 * X)

private theorem evenPolynomial_zero (P : Fin (m+1) → ℚ[X]) (hp : P 0 ≠ 0) :
    evenPolynomial P 0 ≠ 0 := by
  have ht : twice (m := m) 0 = 0 := by ext; simp [twice]
  rw [evenPolynomial, ht, Fin.val_zero, pow_zero, C_1, one_mul, Ne, comp_eq_zero_iff]
  rintro (h | ⟨_, h⟩)
  · exact hp h
  · have hdeg := congrArg natDegree h
    rw [natDegree_C_mul_X _ (by norm_num), natDegree_C] at hdeg
    omega

private theorem evenPolynomial_degree {d : ℕ} (P : Fin (m+1) → ℚ[X])
    (hd : ∀ i, (P i).natDegree ≤ d) (j : Fin (m/2+1)) :
    (evenPolynomial P j).natDegree ≤ d := by
  unfold evenPolynomial
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add, natDegree_comp,
    natDegree_C_mul_X _ (by norm_num), mul_one]
  exact hd _

/-- The restriction to even rows discards all odd shifts. Multiplication by
`(-1)^n` cancels the signs except for one sign per surviving shift. -/
private theorem evenPolynomial_rows {P : Fin (m+1) → ℚ[X]} {u : ℕ → ℚ}
    (hu : EulerEquation P (signedPullback u)) : EulerEquation (evenPolynomial P) u := by
  intro n
  let F (i : Fin (m+1)) := if i.val ≤ 2*n then
    (P i).eval ((2*n : ℕ):ℚ) * signedPullback u (2*n-i.val) else 0
  have hi : Function.Injective (twice (m := m)) := by
    intro x y he
    have h := congrArg Fin.val he
    simp only [twice] at h
    exact Fin.ext (by omega)
  have hz : (∑ j : Fin (m/2+1), F (twice j)) = 0 := by
    rw [← sum_image hi.injOn]
    refine Eq.trans (sum_subset (subset_univ _) ?_) (hu (2*n))
    intro i _ hni
    have hodd : ¬Even i.val := by
      intro he
      rw [Nat.even_iff] at he
      exact hni (mem_image.mpr ⟨⟨i.val/2, by omega⟩, mem_univ _, Fin.ext (by dsimp [twice]; omega)⟩)
    unfold F signedPullback
    split
    · rw [if_neg (by rw [Nat.even_iff] at hodd ⊢; omega), mul_zero]
    · rfl
  have hs := congrArg ((-1 : ℚ)^n * ·) hz
  rw [mul_sum, mul_zero] at hs
  refine Eq.trans (sum_congr rfl ?_) hs
  intro j _
  have h2 : (twice (m := m) j).val = 2*j.val := rfl
  by_cases hj : j.val ≤ n
  · have he : Even (2*n - 2*j.val) := by rw [Nat.even_iff]; omega
    have hsign : (-1 : ℚ)^n * (-1 : ℚ)^(n-j.val) = (-1 : ℚ)^j.val := by
      rw [← pow_add, show n + (n-j.val) = j.val + 2*(n-j.val) by omega,
        pow_add, pow_mul]
      norm_num
    rw [if_pos hj, evenPolynomial, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X]
    unfold F signedPullback
    rw [h2, if_pos (by omega), if_pos he, Nat.cast_mul, Nat.cast_ofNat,
      show (2*n - 2*j.val)/2 = n - j.val by omega, ← hsign]
    ring
  · rw [if_neg hj]
    unfold F
    rw [h2, if_neg (by omega), mul_zero]

/-- A rational differential order bound after the quadratic pullback is
already a bound before the pullback. -/
theorem HasRationalOrderAtMost.of_signedPullback {d : ℕ} {u : ℕ → ℚ}
    (h : HasRationalOrderAtMost d (PowerSeries.mk (signedPullback u))) :
    HasRationalOrderAtMost d (PowerSeries.mk u) := by
  obtain ⟨m,P,hp,hd,hu⟩ := eulerEquation_of_rational_order h
  exact (evenPolynomial_rows hu).rational_order (evenPolynomial_zero P hp)
    (evenPolynomial_degree P hd)

end
end BinomialPowerSums.DifferentialBound

namespace BinomialPowerSums.TensorChains
open DifferentialBound

/-- The order bound in Theorem 9.1 for the normalized alternating seed in
its original variable, before the quadratic pullback. -/
theorem alternating_order_upper (r : ℕ) (hr : 2 ≤ r) :
    HasRationalOrderAtMost (r^2/4) (PowerSeries.mk fun n ↦ (alternating r n : ℚ)) :=
  HasRationalOrderAtMost.of_signedPullback (signed_order_upper r hr)

end BinomialPowerSums.TensorChains
