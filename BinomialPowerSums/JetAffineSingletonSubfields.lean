import BinomialPowerSums.JetAffineSingletonCompositum

/-!
# Maximal joint degree passes to arbitrary subfields

First choose a basis in each smaller field. Extend its image in the
corresponding larger factor to a transcendence basis there. The
concatenation of these extended bases is independent because its
size attains the joint degree and it algebraically generates the
compositum. The original lists are a literal subfamily.
-/

namespace BinomialPowerSums.CompositumDegree

open Set
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {K L I : Type} [Field K] [Field L] [Algebra K L]

private theorem subbasis (A B : IntermediateField K L) (h : A ≤ B) :
    ∃ (s : Set A) (t : Set B) (e : s ↪ t),
      IsTranscendenceBasis K ((↑) : s → A) ∧ IsTranscendenceBasis K ((↑) : t → B) ∧
      ∀ j : s, IntermediateField.inclusion h j.val = (e j).val := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K A
  let φ := IntermediateField.inclusion h
  have hi : AlgebraicIndependent K (φ ∘ ((↑) : s → A)) :=
    hs.1.map' (f:=φ) φ.injective
  obtain ⟨t,ht,hb⟩ := exists_isTranscendenceBasis_superset
    (R := K) (s := range (φ ∘ ((↑) : s → A))) hi.to_subtype_range
  let e : s ↪ t :=
    ⟨fun j => ⟨φ j.val,ht (mem_range_self j)⟩,
      fun _ _ he => Subtype.ext (φ.injective (congrArg Subtype.val he))⟩
  exact ⟨s,t,e,hs,hb,fun _ => rfl⟩

private theorem finite_basis {A : IntermediateField K L} {s : Set A}
    (hs : IsTranscendenceBasis K ((↑) : s → A)) {d : ℕ} (he : Algebra.trdeg K A = d) :
    Finite s :=
  Cardinal.mk_lt_aleph0_iff.mp (by rw [hs.cardinalMk_eq_trdeg,he]; exact Cardinal.natCast_lt_aleph0)

theorem subfields [Fintype I] (A B : I → IntermediateField K L)
    (h : ∀ i, A i ≤ B i) (a b : I → ℕ)
    (ha : ∀ i, Algebra.trdeg K (A i) = a i) (hb : ∀ i, Algebra.trdeg K (B i) = b i)
    (ht : Algebra.trdeg K ↥(⨆ i, B i) = ↑(∑ i, b i)) :
    Algebra.trdeg K ↥(⨆ i, A i) = ↑(∑ i, a i) := by
  choose s t e hs ht' he using fun i => subbasis (A i) (B i) (h i)
  let x : ∀ i, s i → A i := fun _ => Subtype.val
  let y : ∀ i, t i → B i := fun _ => Subtype.val
  let : ∀ i, Fintype (s i) := fun i => @Fintype.ofFinite _ (finite_basis (hs i) (ha i))
  let : ∀ i, Fintype (t i) := fun i => @Fintype.ofFinite _ (finite_basis (ht' i) (hb i))
  have hfull := row_basis B y ht' b hb ht
  let E : (Σ i, s i) ↪ (Σ i, t i) := Function.Embedding.sigmaMap
    (Function.Embedding.refl _) e
  let φ := IntermediateField.inclusion (show (⨆ i, A i) ≤ ⨆ i, B i from iSup_mono h)
  have hxy : φ ∘ row A x = row B y ∘ E := by
    funext p
    obtain ⟨i,j⟩ := p
    exact Subtype.ext (congrArg (fun z : B i => (z : L)) (he i j))
  apply row_trdeg A x hs a ha
  apply AlgebraicIndependent.of_comp φ
  rw [hxy]
  exact hfull.1.comp E E.injective

end
end BinomialPowerSums.CompositumDegree
