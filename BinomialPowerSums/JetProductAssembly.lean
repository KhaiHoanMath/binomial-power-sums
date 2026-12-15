import BinomialPowerSums.JetProductIndices

/-!
# Assembling separately supported derivative families

A block is independent over a coefficient field containing all the
other blocks. This implies joint independence, even if the collection
or some of its blocks are infinite. We also compare the separated list
with the literal tuple of Theorem 12.1.
-/

namespace BinomialPowerSums.JetProduct

open CompanionJets Set
open FifthComplex (K L)
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

theorem dependent_blocks {K E I : Type} [Field K] [Field E] [Algebra K E]
    {J : I → Type} (x : ∀ i, J i → E) (A : I → IntermediateField K E)
    (h : ∀ i j, i ≠ j → ∀ k, x j k ∈ A i)
    (ha : ∀ i, AlgebraicIndependent (A i) (x i)) :
    AlgebraicIndependent K (fun p : Σ i, J i => x p.1 p.2) := by
  classical
  let z (p : Σ i, J i) := x p.1 p.2
  have ht (s : Finset (Σ i, J i)) : AlgebraicIndepOn K z (s : Set _) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty]
      exact algebraicIndependent_empty_type_iff.mpr (algebraMap K E).injective
    | insert a s hs ih =>
      obtain ⟨i,k⟩ := a
      rw [Finset.coe_insert]
      apply ih.insert
      let T := Algebra.adjoin (A i) (x i '' {k}ᶜ)
      have htr : Transcendental (T.restrictScalars K) (x i k) :=
        (ha i).transcendental_adjoin (s := {k}ᶜ) (by simp)
      refine htr.of_tower_top_of_subalgebra_le (Algebra.adjoin_le ?_)
      rintro _ ⟨⟨j,l⟩,hj,rfl⟩
      by_cases he : i = j
      · subst j
        have hne : l ≠ k := by rintro rfl; exact hs hj
        exact Algebra.subset_adjoin (s := x i '' {k}ᶜ) ⟨l,hne,rfl⟩
      · exact T.algebraMap_mem (⟨_,h i j he l⟩ : A i)
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  simpa only [Set.Finite.coe_toFinset] using ht hs.toFinset

variable (t : Set Label)

private abbrev Parts := (Σ i : t, High i.val) ⊕ (Σ i : t, Low i.val)

private def tag : Parts t → Label × ℕ × ℕ
  | .inl ⟨f,p⟩ => (f.val,p.1.val.val,p.2.val)
  | .inr ⟨f,p⟩ => (f.val,p.1.val,p.2.val)

private theorem parts_exist (p : JetIndex t) :
    ∃ q : Parts t, tag t q = (p.1.1.val,p.1.2.val,p.2.val) ∧
      Sum.elim (highs t) (lows t) q = (jetTuple t p).val := by
  obtain ⟨⟨f,j⟩,k⟩ := p
  by_cases hj : j.val < f.val.homogeneous
  · let i : TaylorIndex f.val := ⟨j.val,by rw [taylor_count]; exact hj⟩
    exact ⟨.inr ⟨f,i,k⟩,rfl,rfl⟩
  · have hk : k.val < f.val.order := by
      have hn : k.val < f.val.depth j := k.isLt
      rwa [Label.depth,if_neg hj] at hn
    exact ⟨.inl ⟨f,⟨j,le_of_not_gt hj⟩,⟨k.val,hk⟩⟩,rfl,rfl⟩

theorem assemble (hi : AlgebraicIndependent K (Sum.elim (highs t) (lows t))) :
    AlgebraicIndependent K (jetTuple t) := by
  choose e he hv using parts_exist t
  have hinj : Function.Injective e := by
    rintro ⟨⟨a,j⟩,d⟩ ⟨⟨b,k⟩,l⟩ hab
    have heq := congrArg (tag t) hab
    rw [he,he] at heq
    obtain ⟨hf,hjk⟩ := Prod.mk.inj heq
    have h : a = b := Subtype.ext hf
    subst b
    obtain ⟨hj,hd⟩ := Prod.mk.inj hjk
    have h' : j = k := Fin.ext hj
    subst k
    have h'' : d = l := Fin.ext hd
    rw [h'']
  apply AlgebraicIndependent.of_comp (jetField t).val
  rw [show ⇑(jetField t).val ∘ jetTuple t =
    Sum.elim (highs t) (lows t) ∘ e from funext fun i => (hv i).symm]
  exact hi.comp e hinj

end
end BinomialPowerSums.JetProduct
