import BinomialPowerSums.OrdinarySecondDigitSpan

/-!
# Coefficient extraction for inhomogeneous sums

Every relation with coefficients integral in the square window
gives a constant relation at each coefficient of the coefficient
series. First remove the terms of maximal weight, then descend.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open PowerSeries Finset Filter
open scoped PowerSeries
noncomputable section

variable {κ : Type*} [Fintype κ]

private theorem multiply_coefficients (f c : κ → ℚ⟦X⟧)
    (h : ∀ n, ∑ i, coeff n (c i) • f i = 0) :
    ∑ i, c i * f i = 0 := by
  ext n
  simp only [map_sum,coeff_mul,map_zero]
  rw [sum_comm]
  apply sum_eq_zero
  rintro ⟨a,b⟩ _
  simpa only [map_sum,map_zero,coeff_smul,smul_eq_mul] using congrArg (coeff b) (h a)

theorem extract_all (w : κ → ℕ) (f c : κ → ℚ⟦X⟧) (hf : ∀ i,Leading (w i) (f i))
    (hc : ∀ i,∀ᶠ p : ℕ in atTop,p.Prime → Bounded p (c i))
    (hrel : ∑ i,c i * f i = 0) (b : ℕ) :
    ∑ i,coeff b (c i) • f i = 0 := by
  suffices ∀ m, (∀ i,c i ≠ 0 → w i ≤ m) → ∑ i,coeff b (c i) • f i = 0 from
    this (univ.sup w) (fun i _ ↦ le_sup (mem_univ i))
  intro m
  induction m generalizing c with
  | zero =>
    intro hw
    have ht := extract_constants (fun i ↦ if w i=0 then f i else 0) c
      (leading_sum w f c hf hc hrel 0 hw) b
    rw [← ht]
    apply sum_congr rfl
    intro i _
    by_cases h : c i=0
    · simp [h]
    · rw [if_pos (Nat.eq_zero_of_le_zero (hw i h))]
  | succ m ih =>
    intro hw
    have ht := extract_constants (fun i ↦ if w i=m+1 then f i else 0) c
      (leading_sum w f c hf hc hrel (m+1) hw)
    let u := fun i ↦ if w i=m+1 then 0 else c i
    have hu (i : κ) : ∀ᶠ p : ℕ in atTop,p.Prime → Bounded p (u i) := by
      filter_upwards [hc i] with p h hp
      unfold u
      split
      · exact Bounded.zero _
      · exact h hp
    have hv : ∑ i,u i*f i = 0 := by
      conv_lhs => rw [← add_zero (∑ i,u i*f i),← multiply_coefficients _ _ ht,← sum_add_distrib]
      convert hrel using 1
      apply sum_congr rfl
      intro i _
      unfold u
      split_ifs <;> simp
    have hlow := ih u hu hv (by
      intro i hi
      dsimp only [u] at hi
      by_cases he : w i=m+1
      · simp [he] at hi
      · have hne : c i ≠ 0 := by simpa [he] using hi
        exact Nat.le_of_lt_succ (lt_of_le_of_ne (hw i hne) he))
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hlow (ht b)).trans (zero_add _))
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold u
    split_ifs <;> simp

end
end BinomialPowerSums.Coincident.DigitTangent
