import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-! # Uniform independence after a fixed finite extension

If every prescribed finite cardinality is independent beyond one common
cutoff, the same property survives adjoining a fixed finite independent
family.  The proof uses submodularity of the algebraic matroid.  A fixed
family of rank `d` cannot create dependencies in `d+1` disjoint blocks
whose union was independent before that family was adjoined.
-/

namespace BinomialPowerSums.UniformFiniteExtension
open Set Finset
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace MatroidArgument

variable {α : Type*} (M : Matroid α)

private def rank (s : Finset α) : ℕ := (M.eRk (s : Set α)).toNat

private theorem finite_rank (s : Finset α) : M.eRk (s : Set α) ≠ ⊤ :=
  (M.isRkFinite_of_finite s.finite_toSet).eRk_lt_top.ne

private theorem cast_rank (s : Finset α) :
    (rank M s : ℕ∞) = M.eRk (s : Set α) :=
  ENat.natCast_toNat (finite_rank M s)

private theorem rank_le_card (s : Finset α) : rank M s ≤ s.card := by
  have h := M.eRk_le_encard (s : Set α)
  rw [← cast_rank M s] at h
  simpa using h

private theorem rank_mono {s t : Finset α} (hst : s ⊆ t) : rank M s ≤ rank M t := by
  exact ENat.toNat_le_toNat (M.eRk_mono (by exact hst)) (finite_rank M t)

private theorem rank_eq_card {s : Finset α} (hs : M.Indep (s : Set α)) :
    rank M s = s.card := by
  have h := hs.eRk_eq_encard
  rw [← cast_rank M s] at h
  simpa using h

private theorem rank_lt_card {s : Finset α} (hs : ¬ M.Indep (s : Set α)) :
    rank M s < s.card := by
  have hne : rank M s ≠ s.card := by
    intro he
    apply hs
    apply (M.indep_iff_eRk_eq_encard_of_finite s.finite_toSet).mpr
    rw [← cast_rank M s,he]
    simp
  exact lt_of_le_of_ne (rank_le_card M s) hne

private theorem rank_submod [DecidableEq α] (s t : Finset α) :
    rank M (s ∩ t) + rank M (s ∪ t) ≤ rank M s + rank M t := by
  have h := M.eRk_submod (s : Set α) (t : Set α)
  rw [← Finset.coe_inter,← Finset.coe_union,← cast_rank M (s ∩ t),
    ← cast_rank M (s ∪ t),← cast_rank M s,← cast_rank M t] at h
  exact_mod_cast h

end MatroidArgument

open MatroidArgument

/-- Uniform finite independence is preserved after retaining a fixed
finite independent set of indices.  The new cutoff also lies beyond
every retained index. -/
theorem matroid_uniform_extension (M : Matroid ℕ)
    (hM : ∀ k : ℕ,∃ N : ℕ,∀ t : Finset ℕ,t.card ≤ k →
      (∀ i ∈ t,N ≤ i) → M.Indep (t : Set ℕ))
    (s : Finset ℕ) (hs : M.Indep (s : Set ℕ)) (n : ℕ) :
    ∃ N : ℕ,(∀ i ∈ s,i < N) ∧ ∀ t : Finset ℕ,t.card ≤ n →
      (∀ i ∈ t,N ≤ i) → M.Indep ((s ∪ t : Finset ℕ) : Set ℕ) := by
  classical
  obtain ⟨N₀,hN₀⟩ := hM (n*(s.card+1))
  by_contra h
  have hbad (N : ℕ) : ∃ t : Finset ℕ,t.card ≤ n ∧
      (∀ i ∈ t,N ≤ i) ∧ ¬ M.Indep ((s ∪ t : Finset ℕ) : Set ℕ) := by
    have h' : ¬ ∀ t : Finset ℕ,t.card ≤ n →
        (∀ i ∈ t,max N (s.sup id+1) ≤ i) →
          M.Indep ((s ∪ t : Finset ℕ) : Set ℕ) := by
      intro hall
      apply h
      refine ⟨max N (s.sup id+1),?_,hall⟩
      intro i hi
      have hi' : i ≤ s.sup id := Finset.le_sup (f:=id) hi
      omega
    push Not at h'
    obtain ⟨t,ht,hT,hdep⟩ := h'
    exact ⟨t,ht,fun i hi ↦ (le_max_left _ _).trans (hT i hi),hdep⟩
  have blocks (k : ℕ) : ∃ t : Finset ℕ,t.card ≤ n*k ∧
      (∀ i ∈ t,N₀ ≤ i) ∧ Disjoint s t ∧
      rank M (s ∪ t)+k ≤ s.card+t.card := by
    induction k with
    | zero =>
      refine ⟨∅,by simp,by simp,by simp,?_⟩
      simpa using (rank_eq_card M hs).le
    | succ k ih =>
      obtain ⟨t,ht,hT,hst,hr⟩ := ih
      obtain ⟨u,hu,hU,hdep⟩ := hbad (max N₀ ((s ∪ t).sup id+1))
      have hdu : Disjoint (s ∪ t) u := by
        apply Finset.disjoint_left.mpr
        intro i hi hui
        have hi' : i ≤ (s ∪ t).sup id := Finset.le_sup (f:=id) hi
        have hui' := hU i hui
        omega
      have hsu : Disjoint s u := hdu.mono_left Finset.subset_union_left
      have htu : Disjoint t u := hdu.mono_left Finset.subset_union_right
      have hsub := rank_submod M (s ∪ t) (s ∪ u)
      have hinter : (s ∪ t) ∩ (s ∪ u) = s := by
        ext i
        have hi : ¬ (i ∈ t ∧ i ∈ u) := by
          rintro ⟨hit,hiu⟩
          exact Finset.disjoint_left.mp htu hit hiu
        simp only [Finset.mem_inter,Finset.mem_union]
        tauto
      have hunion : (s ∪ t) ∪ (s ∪ u) = s ∪ (t ∪ u) := by
        ext i
        simp only [Finset.mem_union]
        tauto
      rw [hinter,hunion,rank_eq_card M hs] at hsub
      have hlt := rank_lt_card M hdep
      rw [Finset.card_union_of_disjoint hsu] at hlt
      refine ⟨t ∪ u,?_,?_,Finset.disjoint_union_right.mpr ⟨hst,hsu⟩,?_⟩
      · rw [Finset.card_union_of_disjoint htu]
        rw [Nat.mul_succ]
        omega
      · intro i hi
        rcases Finset.mem_union.mp hi with hit|hiu
        · exact hT i hit
        · exact (le_max_left _ _).trans (hU i hiu)
      · rw [Finset.card_union_of_disjoint htu]
        omega
  obtain ⟨t,ht,hT,_,hr⟩ := blocks (s.card+1)
  have hi := hN₀ t ht hT
  have hle := rank_mono M (s:=t) (t:=s ∪ t) Finset.subset_union_right
  rw [rank_eq_card M hi] at hle
  omega

section Algebraic

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private theorem comap_indep_iff {ι : Type*} (v : ι → E) (s : Set ι) :
    ((AlgebraicIndependent.matroid K E).comap v).Indep s ↔
      AlgebraicIndependent K (fun i : s ↦ v i.val) := by
  rw [Matroid.comap_indep_iff,AlgebraicIndependent.matroid_indep_iff]
  constructor
  · rintro ⟨hi,hv⟩
    let a : s → v '' s := fun i ↦ ⟨v i.val,⟨i.val,i.property,rfl⟩⟩
    have ha : Function.Injective a := by
      intro i j hij
      exact Subtype.ext (hv i.property j.property (congrArg Subtype.val hij))
    exact hi.comp a ha
  · intro hi
    constructor
    · have he : Set.range (fun i : s ↦ v i.val) = v '' s := by
        ext x
        constructor
        · rintro ⟨i,rfl⟩
          exact ⟨i.val,i.property,rfl⟩
        · rintro ⟨i,his,rfl⟩
          exact ⟨⟨i,his⟩,rfl⟩
      change AlgebraicIndependent K ((↑) : (v '' s) → E)
      exact hi.to_subtype_range' he
    · intro i his j hjs hij
      exact congrArg Subtype.val (hi.injective (show v (⟨i,his⟩ : s).val =
        v (⟨j,hjs⟩ : s).val from hij))

/-- Tuple cutoffs can be made simultaneous for every set with cardinality
at most a fixed bound. -/
theorem uniform_sets (f : ℕ → E)
    (hf : ∀ m : ℕ,∃ N : ℕ,∀ t : Fin m → ℕ,Function.Injective t →
      (∀ i,N ≤ t i) → AlgebraicIndependent K (fun i ↦ f (t i))) (k : ℕ) :
    ∃ N : ℕ,∀ s : Finset ℕ,s.card ≤ k → (∀ i ∈ s,N ≤ i) →
      AlgebraicIndependent K (fun i : s ↦ f i.val) := by
  classical
  choose C hC using hf
  let N := ∑ m ∈ Finset.range (k+1),C m
  refine ⟨N,fun s hs hS ↦ ?_⟩
  have hbound : C s.card ≤ N :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hi := hC s.card (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl).injective
    (fun i ↦ hbound.trans (hS _ (s.orderEmbOfFin_mem rfl i)))
  have h := hi.comp (s.orderIsoOfFin rfl).symm (s.orderIsoOfFin rfl).symm.injective
  have he : (fun i : s ↦ f (s.orderEmbOfFin rfl ((s.orderIsoOfFin rfl).symm i))) =
      (fun i : s ↦ f i.val) := by
    funext i
    change f (((s.orderIsoOfFin rfl) ((s.orderIsoOfFin rfl).symm i)) : ℕ) = f i.val
    rw [OrderIso.apply_symm_apply]
  rw [← he]
  exact h

private theorem uniform_joint_fin (f : ℕ → E)
    (hf : ∀ m : ℕ,∃ N : ℕ,∀ t : Fin m → ℕ,Function.Injective t →
      (∀ i,N ≤ t i) → AlgebraicIndependent K (fun i ↦ f (t i)))
    (d : ℕ) (g : Fin d → E) (hg : AlgebraicIndependent K g) (n : ℕ) :
    ∃ N : ℕ,∀ t : Fin n → ℕ,Function.Injective t → (∀ i,N ≤ t i) →
      AlgebraicIndependent K (Sum.elim g (fun i ↦ f (t i))) := by
  classical
  let v : ℕ → E := fun i ↦ if h : i < d then g ⟨i,h⟩ else f (i-d)
  let M := (AlgebraicIndependent.matroid K E).comap v
  have hM : ∀ k : ℕ,∃ N : ℕ,∀ t : Finset ℕ,t.card ≤ k →
      (∀ i ∈ t,N ≤ i) → M.Indep (t : Set ℕ) := by
    intro k
    obtain ⟨N,hN⟩ := uniform_sets f hf k
    refine ⟨N+d,fun t ht hT ↦ ?_⟩
    let u := t.image (fun i ↦ i-d)
    have hu : u.card ≤ k := (Finset.card_image_le).trans ht
    have hU (i : ℕ) (hi : i ∈ u) : N ≤ i := by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      have hj' := hT j hj
      omega
    let a : t → u := fun i ↦ ⟨i.val-d,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩
    have ha : Function.Injective a := by
      intro i j hij
      have he := congrArg Subtype.val hij
      have hi := hT i.val i.property
      have hj := hT j.val j.property
      apply Subtype.ext
      change i.val-d=j.val-d at he
      omega
    have h := (hN u hu hU).comp a ha
    apply (comap_indep_iff v (t : Set ℕ)).mpr
    change AlgebraicIndependent K (fun i : t ↦ v i.val)
    have he : (fun i : t ↦ v i.val) = (fun i : t ↦ f (a i).val) := by
      funext i
      have hi := hT i.val i.property
      simp only [v,dif_neg (by omega : ¬ i.val < d)]
      rfl
    rw [he]
    exact h
  have hbase : M.Indep ((Finset.range d : Finset ℕ) : Set ℕ) := by
    apply (comap_indep_iff v _).mpr
    let a : ↥(Finset.range d) → Fin d := fun i ↦
      ⟨i.val,Finset.mem_range.mp i.property⟩
    have ha : Function.Injective a := by
      intro i j hij
      exact Subtype.ext (congrArg Fin.val hij)
    have h := hg.comp a ha
    have he : (fun i : ↥(Finset.range d) ↦ v i.val) =
        (fun i ↦ g (a i)) := by
      funext i
      simp only [v,dif_pos (Finset.mem_range.mp i.property)]
      rfl
    change AlgebraicIndependent K (fun i : ↥(Finset.range d) ↦ v i.val)
    rw [he]
    exact h
  obtain ⟨N,_,hN⟩ := matroid_uniform_extension M hM (Finset.range d) hbase n
  refine ⟨N,fun t ht hT ↦ ?_⟩
  let u : Finset ℕ := Finset.univ.image (fun i : Fin n ↦ d+t i)
  have hu : u.card ≤ n := by
    exact (Finset.card_image_le).trans (by simp)
  have hU (i : ℕ) (hi : i ∈ u) : N ≤ i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    have hj := hT j
    omega
  have h := (comap_indep_iff v ((Finset.range d ∪ u : Finset ℕ) : Set ℕ)).mp (hN u hu hU)
  let b : Fin d ⊕ Fin n → ℕ := Sum.elim Fin.val (fun i ↦ d+t i)
  have hb : Function.Injective b := by
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (Fin.ext hxy)
      | inr j =>
        change i.val=d+t j at hxy
        have hi := i.isLt
        omega
    | inr i =>
      cases y with
      | inl j =>
        change d+t i=j.val at hxy
        have hj := j.isLt
        omega
      | inr j =>
        exact congrArg Sum.inr (ht (Nat.add_left_cancel hxy))
  have hmem (z : Fin d ⊕ Fin n) : b z ∈ Finset.range d ∪ u := by
    cases z with
    | inl i => exact Finset.mem_union_left _ (Finset.mem_range.mpr i.isLt)
    | inr i => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  let a : Fin d ⊕ Fin n → (Finset.range d ∪ u : Finset ℕ) := fun z ↦ ⟨b z,hmem z⟩
  have ha : Function.Injective a := by
    intro i j hij
    exact hb (congrArg Subtype.val hij)
  have hi := h.comp a ha
  have he : (fun z : Fin d ⊕ Fin n ↦ v (a z).val) = Sum.elim g (fun i ↦ f (t i)) := by
    funext z
    cases z with
    | inl i =>
      change v i.val=g i
      simp only [v,dif_pos i.isLt]
    | inr i =>
      change v (d+t i)=f (t i)
      simp only [v,dif_neg (by omega : ¬ d+t i < d),Nat.add_sub_cancel_left]
  rw [← he]
  exact hi

/-- A single new cutoff works for every tuple of the requested size,
jointly with any fixed finite independent family.  Its members may be
arbitrary elements of the ambient field. -/
theorem uniform_joint_finite (f : ℕ → E)
    (hf : ∀ m : ℕ,∃ N : ℕ,∀ t : Fin m → ℕ,Function.Injective t →
      (∀ i,N ≤ t i) → AlgebraicIndependent K (fun i ↦ f (t i)))
    {ι : Type*} [Finite ι] (g : ι → E) (hg : AlgebraicIndependent K g) (n : ℕ) :
    ∃ N : ℕ,∀ t : Fin n → ℕ,Function.Injective t → (∀ i,N ≤ t i) →
      AlgebraicIndependent K (Sum.elim (fun i ↦ f (t i)) g) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  obtain ⟨N,hN⟩ := uniform_joint_fin f hf (Fintype.card ι)
    (fun i ↦ g (e.symm i)) (hg.comp e.symm e.symm.injective) n
  refine ⟨N,fun t ht hT ↦ ?_⟩
  let a : Fin n ⊕ ι ≃ Fin (Fintype.card ι) ⊕ Fin n :=
    (Equiv.sumCongr (Equiv.refl (Fin n)) e).trans (Equiv.sumComm _ _)
  have h := (hN t ht hT).comp a a.injective
  have he : (fun z : Fin n ⊕ ι ↦
      Sum.elim (fun i ↦ g (e.symm i)) (fun i ↦ f (t i)) (a z)) =
      Sum.elim (fun i ↦ f (t i)) g := by
    funext z
    cases z with
    | inl i => rfl
    | inr i =>
      change g (e.symm (e i))=g i
      rw [Equiv.symm_apply_apply]
  rw [← he]
  exact h

/-- Uniform finite independence persists over the field generated by
any fixed finite subset of the ambient field.  The adjoined elements
need not themselves be independent. -/
theorem uniform_over_finite_adjoin (f : ℕ → E)
    (hf : ∀ m : ℕ,∃ N : ℕ,∀ t : Fin m → ℕ,Function.Injective t →
      (∀ i,N ≤ t i) → AlgebraicIndependent K (fun i ↦ f (t i)))
    (s : Set E) (hs : s.Finite) (n : ℕ) :
    ∃ N : ℕ,∀ t : Fin n → ℕ,Function.Injective t → (∀ i,N ≤ t i) →
      AlgebraicIndependent (IntermediateField.adjoin K s) (fun i ↦ f (t i)) := by
  classical
  obtain ⟨b,hb⟩ := (AlgebraicIndependent.matroid K E).exists_isBasis s
  have hb' := AlgebraicIndependent.matroid_isBasis_iff.mp hb
  have hfinite : b.Finite := hs.subset hb'.2.1
  let : Finite b := hfinite.to_subtype
  let R₀ := Algebra.adjoin K b
  let R₁ := Algebra.adjoin K s
  have hle : R₀ ≤ R₁ := Algebra.adjoin_mono hb'.2.1
  let : Algebra R₀ R₁ := (Subalgebra.inclusion hle).toAlgebra
  let : IsScalarTower R₀ R₁ E := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsAlgebraic R₀ R₁ := ⟨fun x ↦ by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom R₀ R₁ E) Subtype.val_injective]
    change IsAlgebraic R₀ x.val
    exact (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hb).mpr
      (isAlgebraic_algebraMap x)⟩
  obtain ⟨N,hN⟩ := uniform_joint_finite f hf (fun i : b ↦ (i : E)) hb'.1 n
  refine ⟨N,fun t ht hT ↦ ?_⟩
  have hrange : Set.range (fun i : b ↦ (i : E))=b := by simp
  have h₀ : AlgebraicIndependent R₀ (fun i ↦ f (t i)) := by
    change AlgebraicIndependent (Algebra.adjoin K b) (fun i ↦ f (t i))
    rw [← hrange]
    exact (AlgebraicIndependent.sumElim_iff.mp (hN t ht hT)).2
  have h₁ : AlgebraicIndependent R₁ (fun i ↦ f (t i)) := h₀.extendScalars R₁
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr h₁

end Algebraic

end
end BinomialPowerSums.UniformFiniteExtension
