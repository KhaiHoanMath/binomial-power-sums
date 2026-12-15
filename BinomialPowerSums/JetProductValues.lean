import BinomialPowerSums.JetProductConsequences

/-!
# Rational linear combinations of companions

An algebraically independent family of generating functions gives
linearly independent rational germs. On their rational span, linear
independence is also sufficient, with any finite changes of the
coefficients in any row.
-/

namespace BinomialPowerSums.CompanionJets

open Set Module GermJets RationalGermDerivativeFields
open FifthComplex (K L)
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 8000

variable {I J : Type} {u : I → ℕ → ℚ} {v : J → ℕ → ℚ}

private theorem compare_generators {k l : Type} [Field k] [Field l] [Algebra k l]
    [Fintype I] [Fintype J] {u : I → l} {v : J → l}
    (hu : AlgebraicIndependent k u) (h : ∀ i, u i ∈ Algebra.adjoin k (range v)) :
    Fintype.card I ≤ Fintype.card J ∧
      (Fintype.card J ≤ Fintype.card I → AlgebraicIndependent k v) := by
  let A := Algebra.adjoin k (range v)
  let y : J → A := fun j => ⟨_,Algebra.subset_adjoin (mem_range_self j)⟩
  let x : I → A := fun i => ⟨_,h i⟩
  have hi : AlgebraicIndependent k x := AlgebraicIndependent.of_comp A.val hu
  have hgen : Algebra.adjoin k (range y) = ⊤ := by
    apply Subalgebra.map_injective (f := A.val) Subtype.val_injective
    rw [← Algebra.adjoin_image, ← range_comp, Algebra.map_top, Subalgebra.range_val]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range y)) A := by
    constructor
    intro a
    have ha : a ∈ Algebra.adjoin k (range y) := by rw [hgen]; trivial
    exact isAlgebraic_algebraMap (A := A) (⟨a, ha⟩ : Algebra.adjoin k (range y))
  have hle : Cardinal.mk I ≤ Cardinal.mk J := hi.cardinalMk_le_trdeg.trans
    ((Algebra.IsAlgebraic.trdeg_le_cardinalMk k (range y)).trans Cardinal.mk_range_le)
  simp only [Cardinal.mk_fintype,Nat.cast_le] at hle
  refine ⟨hle,fun he => ?_⟩
  have hdim : Cardinal.mk J ≤ Algebra.trdeg k A := by
    rw [Cardinal.mk_fintype,le_antisymm he hle,← Cardinal.mk_fintype]
    exact hi.cardinalMk_le_trdeg
  have hfaith : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).2 (algebraMap k A).injective
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k y hdim).1.map'
    (f:=A.val) Subtype.val_injective

private theorem compare_count [Fintype I] [Fintype J]
    (hu : AlgebraicIndependent K (series ∘ u)) (h : germSpan u ≤ germSpan v) :
    Fintype.card I ≤ Fintype.card J ∧
      (Fintype.card J ≤ Fintype.card I → AlgebraicIndependent K (series ∘ v)) := by
  apply compare_generators hu
  intro i
  exact series_mem_of_germ_mem_span (v:=v) (h (Submodule.subset_span (mem_range_self i)))
    _ (fun j => Algebra.subset_adjoin (mem_range_self j))

theorem independent_germs (hu : AlgebraicIndependent K (series ∘ u)) :
    LinearIndependent ℚ (fun i => (u i : SequenceGerm)) := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro t
  let w (i : t) := u i.val
  have : Module.Finite ℚ (germSpan w) := Module.Finite.span_of_finite _ (finite_range _)
  obtain ⟨a,_,ha⟩ := representatives (germSpan w)
  have hw : AlgebraicIndependent K (series ∘ w) := hu.comp _ Subtype.val_injective
  have h := (compare_count hw ha.ge).1
  rw [Fintype.card_fin] at h
  exact linearIndependent_iff_card_le_finrank_span.mpr h

theorem independent_from_span [Fintype I] [Fintype J]
    (hu : AlgebraicIndependent K (series ∘ u)) (h : germSpan v ≤ germSpan u)
    (hv : LinearIndependent ℚ (fun j => (v j : SequenceGerm))) :
    AlgebraicIndependent K (series ∘ v) := by
  have : Module.Finite ℚ (germSpan u) := Module.Finite.span_of_finite _ (finite_range _)
  obtain ⟨R,hR,he,hd⟩ := complement h
  have := finite_subspace hR
  obtain ⟨a,_,ha⟩ := representatives R
  have hsum : germSpan u ≤ germSpan (Sum.elim v a) := by rw [span_sum,ha,he]
  have hm : Fintype.card (J ⊕ Fin (finrank ℚ R)) ≤ Fintype.card I := by
    rw [Fintype.card_sum,Fintype.card_fin,← finrank_span_eq_card hv,
      ← finrank_span_eq_card (independent_germs hu)]
    exact hd.le
  exact ((compare_count hu hsum).2 hm).comp Sum.inl Sum.inl_injective

/-- Linear independence of the germs is the only obstruction in the
span of a system with algebraically independent series. -/
theorem independent_iff_germs (hu : AlgebraicIndependent K (series ∘ u))
    (h : germSpan v ≤ germSpan u) :
    AlgebraicIndependent K (series ∘ v) ↔
      LinearIndependent ℚ (fun j => (v j : SequenceGerm)) := by
  classical
  refine ⟨independent_germs,fun hv => algebraicIndependent_of_finite_type fun t ht => ?_⟩
  let := ht.fintype
  let w (j : t) := v j.val
  let S := range fun j => (w j : SequenceGerm)
  have hs : S.Finite := finite_range _
  have hh : (hs.toFinset : Set SequenceGerm) ⊆ (germSpan u : Set SequenceGerm) := by
    rw [hs.coe_toFinset]
    rintro _ ⟨j,rfl⟩
    exact h (Submodule.subset_span (mem_range_self j.val))
  obtain ⟨T,hT,hS⟩ := Submodule.subset_span_finite_of_subset_span hh
  have ht' (x : T) : ∃ i, (u i : SequenceGerm) = x.val := hT x.prop
  choose a ha using ht'
  let A := range a
  let := (finite_range a).fintype
  let b (i : A) := u i.val
  have hspan : germSpan w ≤ germSpan b := by
    apply Submodule.span_le.mpr
    rw [hs.coe_toFinset] at hS
    apply hS.trans
    apply SetLike.coe_subset_coe.mpr
    apply Submodule.span_mono
    intro x hx
    exact ⟨⟨a ⟨x,hx⟩,mem_range_self _⟩,ha ⟨x,hx⟩⟩
  exact independent_from_span (u:=b) (hu.comp _ Subtype.val_injective) hspan
    (hv.comp _ Subtype.val_injective)

end
end BinomialPowerSums.CompanionJets
