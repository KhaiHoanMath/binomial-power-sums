import BinomialPowerSums.LowOrders
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-! # Converting backward relations to forward recurrences of their actual width -/

namespace BinomialPowerSums

open Finset Filter Polynomial

/-- Delete zero endpoints and reverse a backward-indexed relation.  Translation by
the largest surviving shift ensures that the new identity uses forward indices. -/
theorem trim_backward {K : Type*} [Field K] [CharZero K] (u : ℕ → K) {m : ℕ}
    (P : Fin (m+1) → K[X]) (hn : ∃ i, P i ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n : K) * u (n-i.val) = 0) :
    ∃ d ≤ m, HasPolynomialRecurrence u d := by
  classical
  let q (i : ℕ) : K[X] := if hi : i < m+1 then P ⟨i,hi⟩ else 0
  have qval (k : Fin (m+1)) : q k = P k := dif_pos k.isLt
  let S := (range (m+1)).filter (fun i ↦ q i ≠ 0)
  obtain ⟨i,hi⟩ := hn
  have hne : S.Nonempty := ⟨i.val, mem_filter.mpr
    ⟨mem_range.mpr i.isLt, by simpa only [qval] using hi⟩⟩
  let a := S.min' hne
  let b := S.max' hne
  have ha : a ∈ S := S.min'_mem hne
  have hb : b ∈ S := S.max'_mem hne
  have hab : a ≤ b := S.min'_le _ hb
  have hbm : b ≤ m := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hb).1)
  let d := b-a
  let p (j : ℕ) := (q (b-j)).comp (X+C (b : K))
  refine ⟨d, by dsimp [d]; omega, p, ?_, ?_, ?_⟩
  · exact comp_X_add_C_ne_zero_iff.mpr (by simpa [Nat.sub_zero] using (mem_filter.mp hb).2)
  · have hbd : b-d = a := by dsimp [d]; omega
    exact comp_X_add_C_ne_zero_iff.mpr (by simpa only [hbd] using (mem_filter.mp ha).2)
  · obtain ⟨N,hN⟩ := eventually_atTop.mp h
    refine ⟨N, ?_⟩
    intro n hNn
    let F (l : ℕ) := (q l).eval ((n+b : ℕ) : K) * u (n+b-l)
    calc
      ∑ j ∈ range (d+1), (p j).eval (n : K) * u (n+j) =
        ∑ k ∈ Icc a b, F k := by
          apply sum_bij' (fun j _ ↦ b-j) (fun k _ ↦ b-k)
          · intro j hj
            have hj' := mem_range.mp hj
            apply mem_Icc.mpr
            dsimp [d] at hj'
            omega
          · intro k hk
            obtain ⟨hl,hu⟩ := mem_Icc.mp hk
            apply mem_range.mpr
            dsimp [d]
            omega
          · intro j hj
            have hj' := mem_range.mp hj
            dsimp [d] at hj'
            omega
          · intro k hk
            obtain ⟨hl,hu⟩ := mem_Icc.mp hk
            omega
          · intro j hj
            have hj' := mem_range.mp hj
            dsimp [d] at hj'
            simp only [F, p, eval_comp, eval_add, eval_X, eval_C, Nat.cast_add,
              show n+b-(b-j) = n+j by omega]
      _ = ∑ k ∈ range (m+1), F k := by
        apply sum_subset
        · intro k hk
          exact mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)
        · intro k hk hkab
          have hq : q k = 0 := by
            by_contra hk'
            have hs : k ∈ S := mem_filter.mpr ⟨hk, hk'⟩
            exact hkab (mem_Icc.mpr ⟨S.min'_le _ hs, S.le_max' _ hs⟩)
          simp [F, hq]
      _ = 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        simpa only [F, qval] using hN (n+b) (by omega)

end BinomialPowerSums
