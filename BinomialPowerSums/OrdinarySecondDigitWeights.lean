import BinomialPowerSums.OrdinarySecondDigitSeparation

/-!
# Separation of weight and exponent in a finite relation

Scaling by the largest remaining prime weight isolates all terms at
that weight. Subtraction and descent give a separate identity at each
weight. Within each such identity the tangent of every exponent vanishes.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open PowerSeries Filter Finset ArithmeticTransfer
open scoped PowerSeries
noncomputable section

variable {ι κ : Type*} [Fintype ι] {e : ι → ℕ} {t : ι → ℚ⟦X⟧} {d : ℕ} {f : ℚ⟦X⟧}

theorem Law.sum (s : Finset κ) (F : κ → ℚ⟦X⟧) (T : κ → ι → ℚ⟦X⟧)
    (h : ∀ i ∈ s, Law e d (F i) (T i)) :
    Law e d (∑ i ∈ s,F i) (∑ i ∈ s,T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Law.zero (e:=e) d)
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem Law.smul (h : Law e d f t) (q : ℚ) : Law e d (q • f) (fun i ↦ q • t i) := by
  simpa only [zero_add,Pi.zero_apply,zero_mul,PowerSeries.smul_eq_C_mul] using
    (Law.constant (e:=e) q).mul h

theorem Law.pow (h : Law e d f t) (k : ℕ) :
    Law e (d*k) (f^k) (fun i ↦ k*f^(k-1)*t i) := by
  induction k with
  | zero =>
    simpa only [Nat.mul_zero,pow_zero,Nat.cast_zero,zero_mul,Pi.zero_def]
      using (Law.one (e:=e))
  | succ k ih =>
    rw [Nat.mul_succ,pow_succ]
    convert ih.mul h using 1
    funext i
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      ring

variable [Fintype κ]

private theorem top_zero (w : κ → ℕ) (F : κ → ℚ⟦X⟧) (T : κ → ι → ℚ⟦X⟧)
    (h : ∀ i, Law e (w i) (F i) (T i)) (hrel : ∑ i,F i = 0)
    (d : ℕ) (hd : ∀ i,w i ≤ d) :
    ∑ i, (if w i=d then F i else 0) = 0 := by
  ext a
  rw [map_zero,map_sum]
  apply Tracks.zero_of_eventually_zero
    (x:=fun p ↦ ∑ i, (p:ℚ)^d * coeff (p*a) (F i))
  · apply Tracks.sum (x := fun i p ↦ (p:ℚ)^d * coeff (p*a) (F i))
    intro i
    split_ifs with he
    · rw [← he]
      exact (h i).tracks a
    · rw [map_zero]
      exact Tracks.higher_weight (lt_of_le_of_ne (hd i) he) ((h i).tracks a)
  · filter_upwards with p _
    rw [← Finset.mul_sum,← map_sum,hrel,map_zero,mul_zero]

theorem weight_zero (w : κ → ℕ) (F : κ → ℚ⟦X⟧) (T : κ → ι → ℚ⟦X⟧)
    (h : ∀ i, Law e (w i) (F i) (T i)) (hrel : ∑ i,F i = 0) (d : ℕ) :
    ∑ i, (if w i=d then F i else 0) = 0 := by
  suffices ∀ m, (∀ i,w i ≤ m) → ∑ i,(if w i=d then F i else 0) = 0 from
    this (univ.sup w) (fun i ↦ le_sup (mem_univ i))
  intro m
  induction m generalizing F T w with
  | zero =>
    intro hw
    by_cases hd : d=0
    · subst d
      exact top_zero w F T h hrel 0 hw
    · simp [fun i ↦ show w i ≠ d by have := hw i; omega]
  | succ n ih =>
    intro hw
    by_cases hd : d=n+1
    · subst d
      exact top_zero w F T h hrel _ hw
    let g (i : κ) := if w i=n+1 then 0 else F i
    let u (i : κ) := if w i=n+1 then 0 else T i
    let v (i : κ) := if w i=n+1 then 0 else w i
    have hg (i : κ) : Law e (v i) (g i) (u i) := by
      dsimp only [g,u,v]
      split_ifs
      · exact Law.zero _
      · exact h i
    have hsum : ∑ i,g i = 0 := by
      have hh := top_zero w F T h hrel (n+1) hw
      rw [← add_zero (∑ i,g i),← hh,← sum_add_distrib]
      convert hrel using 1
      apply sum_congr rfl
      intro i _
      unfold g
      split_ifs <;> simp
    have hv (i) : v i ≤ n := by have := hw i; unfold v; split_ifs <;> omega
    convert ih v g u hg hsum hv using 1
    apply sum_congr rfl
    intro i _
    unfold g v
    split_ifs <;> first | rfl | omega

/-- Every finite relation splits into equal prime weights. At each
weight all separate tangent sums are zero. -/
theorem relation (he : Function.Injective e) (hr : ∀ i,3 ≤ e i)
    (w : κ → ℕ) (F : κ → ℚ⟦X⟧) (T : κ → ι → ℚ⟦X⟧)
    (h : ∀ i, Law e (w i) (F i) (T i)) (hrel : ∑ i,F i = 0) (d : ℕ) :
    (∑ i, (if w i=d then F i else 0) = 0) ∧
      ∀ j, ∑ i,(if w i=d then T i j else 0) = 0 := by
  have hz := weight_zero w F T h hrel d
  refine ⟨hz,?_⟩
  have hs := Law.sum (e:=e) (d:=d) univ
    (fun i ↦ if w i=d then F i else 0) (fun i ↦ if w i=d then T i else 0) (by
      intro i _
      split_ifs with hwd
      · rw [← hwd]
        exact h i
      · exact Law.zero d)
  rw [hz] at hs
  intro j
  simpa only [Finset.sum_apply,ite_apply,Pi.zero_apply] using
    congrFun (hs.zero_tangent he hr) j

end
end BinomialPowerSums.Coincident.DigitTangent
