import BinomialPowerSums.OreDivision

/-! # Rational-function annihilators as explicit left multiples -/

namespace BinomialPowerSums.MinimalAnnihilator

open Polynomial Finset Filter
noncomputable section

/-- A finite list of rational coefficients with its common denominator cleared. -/
theorem clear_rational_relation {K : ℕ} (Q : Fin (K+1) → RatFunc ℂ) :
    ∃ (D : ℂ[X]) (P : Coefficients), D ≠ 0 ∧
      (∀ j : Fin (K+1), algebraMap ℂ[X] (RatFunc ℂ) D * Q j =
        algebraMap ℂ[X] (RatFunc ℂ) (P j.val)) ∧
      (∀ u : ℕ → ℂ, FactorCriterion.Ann Q u ↔ Vanishes K P u) := by
  classical
  let D := ∏ j, (Q j).denom
  let T (j : Fin (K+1)) := ∏ i ∈ univ.erase j, (Q i).denom
  let P (i : ℕ) := if h : i < K+1 then (Q ⟨i,h⟩).num * T ⟨i,h⟩ else 0
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr (fun i _ ↦ (Q i).denom_ne_zero)
  have hsplit (j : Fin (K+1)) : D = (Q j).denom * T j :=
    (mul_prod_erase _ _ (mem_univ j)).symm
  have hP (j : Fin (K+1)) : P j.val = (Q j).num * T j := dif_pos j.isLt
  refine ⟨D,P,hD,fun j ↦ ?_,fun u ↦ ?_⟩
  · rw [hP,hsplit,map_mul,map_mul]
    let ι := algebraMap ℂ[X] (RatFunc ℂ)
    have hn : ι (Q j).denom ≠ 0 :=
      (map_ne_zero_iff ι (RatFunc.algebraMap_injective ℂ)).mpr (Q j).denom_ne_zero
    have he : ι (Q j).denom * Q j = ι (Q j).num := by
      calc
        _ = ι (Q j).denom * (ι (Q j).num / ι (Q j).denom) :=
          congrArg (ι (Q j).denom * ·) (Q j).num_div_denom.symm
        _ = _ := by field_simp
    change ι _ * ι _ * Q j = ι _ * ι _
    rw [mul_right_comm,he]
  · have hev : ∀ᶠ n : ℕ in atTop, action K P u n =
        D.eval (n:ℂ) * FactorCriterion.applyOp Q u n := by
      filter_upwards [Filter.eventually_all.mpr
        (fun j ↦ ArithmeticTransfer.eventually_eval_ne_zero (Q j).denom_ne_zero)] with n hn
      unfold action FactorCriterion.applyOp
      rw [← Fin.sum_univ_eq_sum_range, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [hP,hsplit,eval_mul,eval_mul]
      dsimp [RatFunc.eval]
      field_simp [hn j]
    constructor
    · intro h
      filter_upwards [hev,h] with n he ha
      rw [he,ha,mul_zero]
    · intro h
      filter_upwards [hev,h,ArithmeticTransfer.eventually_eval_ne_zero hD] with n he ha hn
      exact (mul_eq_zero.mp (he.symm.trans ha)).resolve_left hn

/-- Every rational-function annihilator is a left multiple of the least
polynomial annihilator over the fraction field. The displayed coefficient
identity is the Ore multiplication rule with the translation X ↦ X+t. -/
theorem every_annihilator_left_multiple {d : ℕ} {f : ℕ → ℂ} (M : Coefficients)
    (hlast : M d ≠ 0) (hm : HasLeastRecurrenceOrder f d) (hf : Vanishes d M f)
    {K : ℕ} (Q : Fin (K+1) → RatFunc ℂ) (hQ : FactorCriterion.Ann Q f) :
    ∃ c : Fin (K+1) → RatFunc ℂ, ∀ i : ℕ,
      (if h : i < K+1 then Q ⟨i,h⟩ else 0) =
      ∑ t, c t * algebraMap ℂ[X] (RatFunc ℂ) (translated (truncate d M) t.val i) := by
  obtain ⟨D,P,hD,he,hp⟩ := clear_rational_relation Q
  obtain ⟨c,hc⟩ := rational_left_multiple M hlast hm hf K P ((hp f).mp hQ)
  let ι := algebraMap ℂ[X] (RatFunc ℂ)
  have hn : ι D ≠ 0 := (map_ne_zero_iff ι (RatFunc.algebraMap_injective ℂ)).mpr hD
  refine ⟨fun t ↦ (ι D)⁻¹ * c t,fun i ↦ ?_⟩
  change _ = ∑ t, (ι D)⁻¹ * c t * ι _
  simp_rw [mul_assoc]
  rw [← mul_sum, ← hc]
  by_cases hi : i < K+1
  · simp only [dif_pos hi,truncate,if_pos (show i ≤ K by omega)]
    rw [← he ⟨i,hi⟩]
    exact (inv_mul_cancel_left₀ hn _).symm
  · simp [hi,truncate,show ¬i ≤ K by omega]

end
end BinomialPowerSums.MinimalAnnihilator
