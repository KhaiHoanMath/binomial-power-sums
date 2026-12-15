import BinomialPowerSums.ComplexSeedCyclic

/-!
# Differential order from cyclic dimension

In a finite-dimensional cyclic differential module, the first d
iterates of the generator are independent and the next iterate belongs
to their span. This also applies in quotients by differential subspaces.
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient ComplexSeed
open scoped Differential
noncomputable section

variable {F V : Type*} [Field F] [Differential F] [AddCommGroup V] [Module F V]
  (D : Connection F V) (v : V)

def DependentAt (m : ℕ) : Prop :=
  ∃ R : Fin (m+1) → F, (∃ i, R i ≠ 0) ∧ (∑ i, R i • (D.deriv^[i.val]) v) = 0

theorem order_exists [Module.Finite F (D.cyclic v)] :
    ∃ m, IsLeast {k | DependentAt D v k} m := by
  classical
  have h : ∃ k, DependentAt D v k := by
    let m := Module.finrank F (D.cyclic v)
    let z (i : Fin (m+1)) : D.cyclic v :=
      ⟨_,Submodule.subset_span (Set.mem_range_self i.val)⟩
    have hd : ¬ LinearIndependent F z := by
      intro hi
      have hle := hi.fintype_card_le_finrank
      rw [Fintype.card_fin] at hle
      exact Nat.not_succ_le_self _ hle
    obtain ⟨R,hR,hn⟩ := (Fintype.not_linearIndependent_iff (R := F) (v := z)).mp hd
    refine ⟨m,R,hn,?_⟩
    have hz := congrArg (D.cyclic v).subtype hR
    rw [map_sum,map_zero] at hz
    simpa only [map_smul,Submodule.subtype_apply,z] using hz
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hk => Nat.find_min' h hk⟩

theorem order_independent {m : ℕ} (h : IsLeast {k | DependentAt D v k} m) :
    LinearIndependent F (fun i : Fin m => (D.deriv^[i.val]) v) := by
  cases m with
  | zero => exact linearIndependent_empty_type
  | succ n =>
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    by_contra hn
    exact Nat.not_succ_le_self n (h.2 ⟨a,⟨i,hn⟩,ha⟩)


theorem order_span {m : ℕ} (h : IsLeast {k | DependentAt D v k} m) :
    D.cyclic v = initialSpan D v m := by
  obtain ⟨R,⟨i,hi⟩,hR⟩ := h.1
  rw [Fin.sum_univ_castSucc] at hR
  have hlast : R (Fin.last m) ≠ 0 := by
    intro hz
    rw [hz,zero_smul,add_zero] at hR
    exact hi (Fin.lastCases hz
      (Fintype.linearIndependent_iff.mp (order_independent D v h)
        (fun j => R j.castSucc) hR) i)
  have hmem (k) (hk : k < m) : (D.deriv^[k]) v ∈ initialSpan D v m :=
    Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩
  have hs : (D.deriv^[m]) v ∈ initialSpan D v m := by
    apply (Submodule.smul_mem_iff _ hlast).mp
    rw [show R (Fin.last m) • (D.deriv^[m]) v =
        -∑ j : Fin m, R j.castSucc • (D.deriv^[j.val]) v
      from eq_neg_of_add_eq_zero_right hR]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (hmem _ j.isLt))
  have ht : D.Stable (initialSpan D v m) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      rw [← Function.iterate_succ_apply' D.deriv j.val v]
      rcases (show j.val+1 ≤ m from j.isLt).lt_or_eq with hj|hj
      · exact hmem _ hj
      · rw [show j.val.succ = m from hj]
        exact hs
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x hx hd =>
      rw [D.leibniz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hd)
  have hv : v ∈ initialSpan D v m := by
    rcases Nat.eq_zero_or_pos m with hm|hm
    · subst m
      exact hs
    · exact hmem 0 hm
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact Set.MapsTo.iterate (s := (initialSpan D v m : Set V)) ht n hv
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨j.val,rfl⟩

theorem least_order [Module.Finite F (D.cyclic v)] :
    IsLeast {k | DependentAt D v k} (Module.finrank F (D.cyclic v)) := by
  obtain ⟨m,hm⟩ := order_exists D v
  have hr : Module.finrank F (D.cyclic v) = m := by
    rw [order_span D v hm,initialSpan,finrank_span_eq_card (order_independent D v hm),
      Fintype.card_fin]
  rw [hr]
  exact hm

end
end BinomialPowerSums.SeedMixture
