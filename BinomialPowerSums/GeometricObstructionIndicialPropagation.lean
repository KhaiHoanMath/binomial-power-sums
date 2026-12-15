import BinomialPowerSums.SeedJetRelations
import BinomialPowerSums.SeedPropagationPair

/-! # Detection from any nonzero scalar Bessel product

The raising operator applied 2s times carries the distinguished entry
to the opposite corner with a positive integral multiplicity. Two wrap
steps send that corner back to the distinguished coordinate and kill
all other entries. Constant relations are stable under both operations.
Thus a nonzero distinguished series detects the distinguished coordinate
of every constant relation, without any normalization of its initial jets.
-/

namespace BinomialPowerSums.SeedPropagation.Pair

open Polynomial Matrix Finset SeedFactorialContinuation SeedJetEvaluation
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

private theorem raise_vec (ε : K) (v : Index s → K) (a b : Fin (s+1)) :
    (raise s ε *ᵥ v) (a,b) =
      (if a = 0 then 0 else v (a-1,b)) + (if b = 0 then 0 else v (a,b-1)) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [Matrix.mulVec,dotProduct,raise_apply,ha,hb,ite_mul,add_mul,sum_add_distrib]

private theorem wrap_vec (ε : K) (v : Index s → K) (a b : Fin (s+1)) :
    (wrap s ε *ᵥ v) (a,b) =
      (if a = 0 then v (a-1,b) else 0) + (if b = 0 then ε * v (a,b-1) else 0) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [Matrix.mulVec,dotProduct,wrap_apply,ha,hb,ite_mul,add_mul,sum_add_distrib]

/-- Exactly the initial scalar coordinate reaches a given index after
the minimum number of raises. Its multiplicity counts directed paths. -/
theorem raise_paths (ε : K) (c : Index s → K) (n : ℕ) (a b : Fin (s+1))
    (h : a.val + b.val = n) :
    ∃ m : ℕ, 0 < m ∧ ((raise s ε).mulVec^[n] c) (a,b) = (m : K) * c (0,0) := by
  have hz : (0 : Fin (s+1)).val = 0 := rfl
  induction n generalizing a b with
  | zero =>
    have ha : a = 0 := Fin.ext (by simp; omega)
    have hb : b = 0 := Fin.ext (by simp; omega)
    exact ⟨1,one_pos,by simp [ha,hb]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',raise_vec]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by intro he; simp [ha,he] at h
      rw [if_pos ha,if_neg hb,zero_add]
      exact ih a (b-1) (by rw [Fin.val_sub_one_of_ne_zero hb]; omega)
    by_cases hb : b = 0
    · rw [if_neg ha,if_pos hb,add_zero]
      exact ih (a-1) b (by rw [Fin.val_sub_one_of_ne_zero ha]; omega)
    obtain ⟨m,hm,he⟩ := ih (a-1) b (by rw [Fin.val_sub_one_of_ne_zero ha]; omega)
    obtain ⟨l,hl,hf⟩ := ih a (b-1) (by rw [Fin.val_sub_one_of_ne_zero hb]; omega)
    exact ⟨m+l,by omega,by rw [if_neg ha,if_neg hb,he,hf,Nat.cast_add,add_mul]⟩

/-- Two wrap steps extract the opposite corner, even with an arbitrary
vector in the remaining coordinates. -/
theorem wrap_twice (hs : 0 < s) (ε : K) (v : Index s → K) :
    wrap s ε *ᵥ (wrap s ε *ᵥ v) =
      Pi.single (0,0) (2 * ε * v (Fin.last s,Fin.last s)) := by
  have hlast : (0 : Fin (s+1)) - 1 = Fin.last s := by
    apply Fin.ext
    rw [zero_sub,Fin.coe_neg_one,Fin.val_last]
  have hn : Fin.last s ≠ 0 := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_last,Fin.val_zero] at he
    omega
  funext ⟨a,b⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst a b
    simp only [wrap_vec,hlast,if_true,if_neg hn,zero_add,add_zero,Pi.single_eq_same]
    ring
  · rw [Pi.single_eq_of_ne (by simp [ha,hb])]
    simp [wrap_vec,ha,hb,hlast,hn]
  · rw [Pi.single_eq_of_ne (by simp [ha,hb])]
    simp [wrap_vec,ha,hb,hlast,hn]
  · rw [Pi.single_eq_of_ne (by simp [ha,hb])]
    simp [wrap_vec,ha,hb]

variable [LinearOrder K] [IsStrictOrderedRing K] {ε : K} {H : Index s → LogSeries K}

/-- Every horizontal vector with a nonzero scalar entry detects every
constant relation at the distinguished index. -/
theorem detect_nonzero (hs : 0 < s) (hε : ε * ε = 1)
    (h : Horizontal (raise s ε) (wrap s ε) H) (h₀ : H (0,0) ≠ 0)
    (c : Index s → K) (hc : (fun i => C (c i)) ∈ relations H) : c (0,0) = 0 := by
  have hrel := h.stable.constant_shifts (grading hs ε) (normal s ε hε)
  have ha (n : ℕ) : (fun i => C (((raise s ε).mulVec^[n] c) i)) ∈ relations H := by
    induction n with
    | zero => exact hc
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hrel _ ih).1
  obtain ⟨m,hm,he⟩ := raise_paths ε c (2*s) (Fin.last s) (Fin.last s)
    (by rw [Fin.val_last,two_mul])
  have hw := (hrel _ (hrel _ (ha (2*s))).2).2
  rw [wrap_twice hs,he] at hw
  let u := 2 * ε * ((m : K) * c (0,0))
  have hval : u • H (0,0) = 0 := by
    change (∑ i, act (C ((Pi.single (0,0) u : Index s → K) i)) (H i)) = 0 at hw
    rw [Finset.sum_eq_single (0,0)] at hw
    · simpa only [Pi.single_eq_same,act_C] using hw
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  have hε' : ε ≠ 0 := by intro hz; simp [hz] at hε
  by_contra hne
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hε')
    (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hne)
  exact h₀ ((smul_eq_zero.mp hval).resolve_left hu)

end
end BinomialPowerSums.SeedPropagation.Pair
