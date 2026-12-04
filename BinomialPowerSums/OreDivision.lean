import BinomialPowerSums.MinimalAnnihilator

/-! # Explicit left multiples in the shift Ore ring

The coefficient of shift `i` in `S^t M` is the polynomial
`M (i-t)` evaluated at `X+t` when `t ≤ i`. This coefficient formula
also specifies the skew product of two operators over the fraction field.
-/

namespace BinomialPowerSums.MinimalAnnihilator

open Polynomial Filter Finset
noncomputable section

/-- Extend a finite coefficient vector by zero. -/
def truncate (d : ℕ) (M : Coefficients) (i : ℕ) : ℂ[X] := if i ≤ d then M i else 0

private theorem vanish_truncate {d : ℕ} {M : Coefficients} {f : ℕ → ℂ}
    (h : Vanishes d M f) : Vanishes d (truncate d M) f := by
  filter_upwards [h] with n hn
  rw [← hn]
  apply sum_congr rfl
  intro i hi
  simp [truncate, show i ≤ d by have := mem_range.mp hi; omega]

/-- Polynomial pseudo-division by a least annihilator produces a nonzero
clearing polynomial and a finite list of polynomial quotient coefficients. -/
theorem polynomial_left_multiple {d : ℕ} {f : ℕ → ℂ} (M : Coefficients)
    (hlast : M d ≠ 0) (hm : MinimalWidth d f) (hf : Vanishes d M f)
    (K : ℕ) (P : Coefficients) (hP : Vanishes K P f) :
    ∃ D : ℂ[X], D ≠ 0 ∧ ∃ c : Fin (K+1) → ℂ[X], ∀ i : ℕ,
      D * truncate K P i = ∑ t, c t * translated (truncate d M) t.val i := by
  classical
  let G (t : Fin (K+1)) := translated (truncate d M) t.val
  let W := Submodule.span ℂ[X] (Set.range G)
  have aux (k : ℕ) (hk : k ≤ K) (p : Coefficients) (hp : Vanishes k p f) :
      ∃ D : ℂ[X], D ≠ 0 ∧ D • truncate k p ∈ W := by
    induction k using Nat.strong_induction_on generalizing p with
    | h k ih =>
      by_cases hkd : k < d
      · have hz : truncate k p = 0 := by
          funext i
          by_cases hi : i ≤ k <;> simp [truncate, hi, hm k hkd p hp i]
        exact ⟨1,one_ne_zero,by simp [hz]⟩
      let t := k-d
      have htd : t+d=k := Nat.sub_add_cancel (by omega)
      let Q := translated (truncate d M) t
      let a := (M d).comp (X+C (t:ℂ))
      have ha : a ≠ 0 := comp_X_add_C_ne_zero_iff.mpr hlast
      have hQk : Q k = a := by
        simp [Q, translated,truncate,show t ≤ k by omega,show k-t=d by omega,a]
      have hq : Q ∈ W := Submodule.subset_span ⟨⟨t,by omega⟩,rfl⟩
      obtain ⟨N,hN⟩ := eventually_atTop.mp (vanish_truncate hf)
      have hQ : Vanishes k Q f := by
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [← htd,action_translated]
        exact hN (n+t) (by omega)
      let R : Coefficients := fun i ↦ a*p i - p k*Q i
      have hRk : R k=0 := by simp [R,hQk,mul_comm]
      have hR : Vanishes k R f := by
        filter_upwards [hp,hQ] with n hn hq'
        rw [action_remainder,hn,hq',mul_zero,mul_zero,sub_self]
      have hmem : ∃ D : ℂ[X], D ≠ 0 ∧ D • truncate k R ∈ W := by
        cases k with
        | zero =>
          have hz : truncate 0 R=0 := by
            funext i
            cases i <;> simp [truncate,hRk]
          exact ⟨1,one_ne_zero,by simp [hz]⟩
        | succ j =>
          have he : truncate (j+1) R = truncate j R := by
            funext i
            by_cases hi : i=j+1
            · simp [hi,truncate,hRk]
            · have he : i ≤ j+1 ↔ i ≤ j := by omega
              simp [truncate,he]
          rw [he]
          exact ih j (by omega) (by omega) R (hR.mono (fun n hn ↦ (action_drop R j f n hRk).symm.trans hn))
      obtain ⟨D,hD,hR'⟩ := hmem
      refine ⟨D*a,mul_ne_zero hD ha,?_⟩
      have he : (D*a) • truncate k p = D • truncate k R + (D*p k) • Q := by
        funext i
        by_cases hi : i ≤ k
        · simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,truncate,if_pos hi,R]
          ring
        · have ht : t ≤ i := by omega
          have hti : ¬i-t ≤ d := by omega
          simp [truncate,hi,Q,translated,ht,hti]
      rw [he]
      exact W.add_mem hR' (W.smul_mem _ hq)
  obtain ⟨D,hD,h⟩ := aux K le_rfl P hP
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ[X]).mp h
  refine ⟨D,hD,c,fun i ↦ ?_⟩
  simpa [G, Finset.sum_apply, smul_eq_mul] using (congrFun hc i).symm

/-- Dividing the polynomial certificate by its nonzero clearing polynomial
gives the coefficients of a left multiplier over ℂ(X). -/
theorem rational_left_multiple {d : ℕ} {f : ℕ → ℂ} (M : Coefficients)
    (hlast : M d ≠ 0) (hm : HasLeastRecurrenceOrder f d) (hf : Vanishes d M f)
    (K : ℕ) (P : Coefficients) (hP : Vanishes K P f) :
    ∃ c : Fin (K+1) → RatFunc ℂ, ∀ i : ℕ,
      algebraMap ℂ[X] (RatFunc ℂ) (truncate K P i) =
      ∑ t, c t * algebraMap ℂ[X] (RatFunc ℂ) (translated (truncate d M) t.val i) := by
  obtain ⟨D,hD,c,h⟩ := polynomial_left_multiple M hlast (minimalWidth_of_least hm) hf K P hP
  let ι := algebraMap ℂ[X] (RatFunc ℂ)
  have hn : ι D ≠ 0 := (map_ne_zero_iff ι (RatFunc.algebraMap_injective ℂ)).mpr hD
  refine ⟨fun t ↦ (ι D)⁻¹ * ι (c t),fun i ↦ ?_⟩
  have he := congrArg ι (h i)
  simp only [map_mul,map_sum] at he
  change ι _ = _
  rw [show (∑ t, (ι D)⁻¹ * ι (c t) * ι (translated (truncate d M) t.val i)) =
    (ι D)⁻¹ * ∑ t, ι (c t) * ι (translated (truncate d M) t.val i) by simp [mul_sum,mul_assoc],← he]
  simp [hn]

end
end BinomialPowerSums.MinimalAnnihilator
