import BinomialPowerSums.OrdinaryCompleteSpaces
import BinomialPowerSums.SignedFreedomMixed

/-!
# Trading a single slot in simultaneous independence

An independent family can be extended by a further variable at the
cost of at most one place in a chosen subfamily, provided the variable
is already transcendental over the part to be retained. Arbitrary
intersections of closures inside an independent set give the same
statement for infinite families.
-/

namespace BinomialPowerSums.Coincident.DigitTangent.Triples

open Set AlgebraicIndependent Algebra
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι κ τ : Type*} {x : ι → L} {y : κ → L} {v : τ → L}

/-- If all but one of the first family's positions are independent
with the second, recover that position by omitting at most one member
of the second family instead. -/
theorem exchange_one [Nonempty κ] (hx : AlgebraicIndependent K x)
    (h : AlgebraicIndependent K (Sum.elim y v)) (i : ι)
    (hm : ∀ j, j ≠ i → x j ∈ range v) :
    ∃ k : κ, AlgebraicIndependent K (Sum.elim (fun l : {l // l ≠ k} ↦ y l.val) x) := by
  classical
  let T := x '' ({i}ᶜ : Set ι)
  let S := fun k : κ ↦ y '' ({k}ᶜ : Set κ) ∪ T
  have hy : Function.Injective y := (h.comp Sum.inl Sum.inl_injective).injective
  have ht : T ⊆ range v := by
    rintro _ ⟨j,hj,rfl⟩
    exact hm j hj
  have hd : (matroid K L).Indep (range (Sum.elim y v)) := h.to_subtype_range
  have hs (k : κ) : S k ⊆ range (Sum.elim y v) := by
    rintro z (⟨j,_,rfl⟩|hz)
    · exact ⟨.inl j,rfl⟩
    · obtain ⟨j,rfl⟩ := ht hz
      exact ⟨.inr j,rfl⟩
  have hi : (⋂ k, S k) ⊆ T := by
    intro z hz
    by_contra hn
    obtain ⟨a,_,rfl⟩ := (mem_iInter.mp hz (Classical.arbitrary κ)).resolve_right hn
    obtain ⟨b,hb,he⟩ := (mem_iInter.mp hz a).resolve_right hn
    exact hb (hy he)
  have hex : ∃ k, Transcendental (Algebra.adjoin K (S k)) (x i) := by
    by_contra! hn
    have hcl : x i ∈ (matroid K L).closure (⋂ k, S k) := by
      rw [hd.closure_iInter_eq_biInter_closure_of_forall_subset hs]
      apply mem_iInter.mpr
      intro k
      rw [matroid_closure_eq]
      exact not_not.mp (hn k)
    have hmem := (matroid K L).closure_subset_closure hi hcl
    rw [matroid_closure_eq] at hmem
    exact hx.transcendental_adjoin (s:={i}ᶜ) (by simp) hmem
  obtain ⟨k,hk⟩ := hex
  refine ⟨k,?_⟩
  let z := Sum.elim (fun l : {l // l ≠ k} ↦ y l.val) x
  apply (AlgebraicIndependent.iff_transcendental_adjoin_image (Sum.inr i)).mpr
  have hsub : z '' ({Sum.inr i}ᶜ : Set ({l // l ≠ k} ⊕ ι)) ⊆ S k := by
    rintro _ ⟨l|j,hj,rfl⟩
    · exact .inl ⟨l.val,l.property,rfl⟩
    · exact .inr ⟨j,fun h ↦ hj (congrArg Sum.inr h),rfl⟩
  refine ⟨?_,hk.of_tower_top_of_subalgebra_le (Algebra.adjoin_mono hsub)⟩
  let A := {j : {l // l ≠ k} ⊕ ι // j ≠ Sum.inr i}
  have hz : Function.Injective (fun l : A ↦ z l.val) := by
    rintro ⟨l|j,hj⟩ ⟨m|n,hn⟩ he
    · exact Subtype.ext (congrArg Sum.inl (Subtype.ext (hy he)))
    · obtain ⟨t,ht⟩ := hm n (fun h ↦ hn (congrArg Sum.inr h))
      exact (Sum.inl_ne_inr (h.injective (show Sum.elim y v (.inl l.val) =
        Sum.elim y v (.inr t) from he.trans ht.symm))).elim
    · obtain ⟨t,ht⟩ := hm j (fun h ↦ hj (congrArg Sum.inr h))
      exact (Sum.inl_ne_inr (h.injective (show Sum.elim y v (.inl m.val) =
        Sum.elim y v (.inr t) from he.symm.trans ht.symm))).elim
    · exact Subtype.ext (congrArg Sum.inr (hx.injective he))
  have hrep (j : A) : ∃ l, Sum.elim y v l = z j.val :=
    hs k (hsub ⟨j.val,j.property,rfl⟩)
  choose f hf using hrep
  have hf' : Function.Injective f := fun a b he ↦
    hz ((hf a).symm.trans ((congrArg (Sum.elim y v) he).trans (hf b)))
  have hv : Sum.elim y v ∘ f = fun a : A ↦ z a.val := funext hf
  exact hv ▸ h.comp f hf'

end
end BinomialPowerSums.Coincident.DigitTangent.Triples
