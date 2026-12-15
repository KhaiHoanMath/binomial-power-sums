import BinomialPowerSums.JetProductDescent

/-!
# Removing a factor from the fixed-field calculation

Write a fixed fraction as a quotient of finite sums of elements
fixed pointwise, with coefficients in the moving field. The equations
expressing that fraction are homogeneous in all those coefficients.
Descend them together, preserving the nonvanishing of the denominator.
-/

namespace BinomialPowerSums.JetProduct

noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 6000

variable {K S : Type} [Field K] [Field S] [Algebra K S]

variable {A T : IntermediateField K S} {H : Set (S ≃ₐ[K] S)}

private theorem sums {x : S} (hx : x ∈ Algebra.adjoin A (T : Set S)) :
    ∃ (I : Type) (_ : Fintype I) (a : I → A) (u : I → S),
      (∀ i, u i ∈ T) ∧ (∑ i, (a i : S) * u i) = x := by
  classical
  have hs : x ∈ Submodule.span A (T : Set S) := by
    have hspan := Algebra.adjoin_eq_span_of_subset A (s:=(T : Set S))
      (fun y hy => Submodule.subset_span
        (show y ∈ (T : Set S) from (Submonoid.closure_le.mpr (show (T : Set S) ⊆
          (T.toSubalgebra.toSubmonoid : Set S) from Set.Subset.rfl)) hy))
    rw [← hspan]
    exact hx
  obtain ⟨a,ha,hx⟩ := Submodule.mem_span_set.mp hs
  refine ⟨↥a.support,inferInstance,fun i => a i.val,Subtype.val,fun i => ha i.prop,?_⟩
  rw [Finsupp.sum,Finset.sum_subtype a.support (p:=fun i => i ∈ a.support)
    (fun _ => Iff.rfl)] at hx
  exact hx

theorem Acts.remove (h : Acts A H) (hf : Fixes H T) {x : S}
    (hx : x ∈ A ⊔ T) (he : ∀ g ∈ H, g x = x) : x ∈ T := by
  classical
  by_cases h0 : x = 0
  · rw [h0]; exact T.zero_mem
  have hl : A ⊔ T ≤ (IntermediateField.adjoin A (T : Set S)).restrictScalars K :=
    by
      apply sup_le
      · intro u hu
        exact (IntermediateField.adjoin A (T : Set S)).algebraMap_mem ⟨u,hu⟩
      · intro u hu
        exact IntermediateField.subset_adjoin A (T : Set S) hu
  obtain ⟨a,ha,b,hb,rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp
    (show x ∈ IntermediateField.adjoin A (T : Set S) from hl hx)
  have hb0 : b ≠ 0 := fun h => h0 (by rw [h,div_zero])
  obtain ⟨I,_,c,u,hu,ha⟩ := sums (A:=A) (T:=T) ha
  obtain ⟨J,_,d,v,hv,hb⟩ := sums (A:=A) (T:=T) hb
  let X : I ⊕ J → S := Sum.elim u (fun j => -(v j * (a/b)))
  let Y : I ⊕ J → S := Sum.elim (fun _ => 0) v
  have hX (g : S ≃ₐ[K] S) (hg : g ∈ H) (i : I ⊕ J) : g (X i) = X i := by
    cases i with
    | inl k => exact hf g hg _ (hu k)
    | inr j =>
      change g (-(v j * (a/b))) = _
      rw [map_neg,map_mul,hf g hg _ (hv j),he g hg]; rfl
  have hu' : (∑ i, ((Sum.elim c d i : A) : S) * X i) = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [X,Sum.elim_inl,Sum.elim_inr,mul_neg,← mul_assoc,
      Finset.sum_neg_distrib,← Finset.sum_mul,ha,hb,mul_div_cancel₀ _ hb0,add_neg_cancel]
  have hv' : (∑ i, ((Sum.elim c d i : A) : S) * Y i) ≠ 0 := by
    rw [Fintype.sum_sum_type]
    simpa only [Y,Sum.elim_inl,Sum.elim_inr,mul_zero,Finset.sum_const_zero,zero_add,hb] using hb0
  obtain ⟨e,hx',hy⟩ := h.descend X Y hX (Sum.elim c d) hu' hv'
  rw [Fintype.sum_sum_type] at hx' hy
  simp only [X,Y,Sum.elim_inl,Sum.elim_inr,mul_neg,← mul_assoc,
    Finset.sum_neg_distrib,← Finset.sum_mul,mul_zero,Finset.sum_const_zero,zero_add] at hx' hy
  rw [← sub_eq_add_neg,sub_eq_zero,mul_comm] at hx'
  rw [(eq_div_iff hy).mpr hx'.symm]
  exact T.div_mem (T.sum_mem fun i _ => T.mul_mem (T.algebraMap_mem _) (hu i))
    (T.sum_mem fun j _ => T.mul_mem (T.algebraMap_mem _) (hv j))

end
end BinomialPowerSums.JetProduct
