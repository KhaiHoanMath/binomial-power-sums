import BinomialPowerSums.UniformFiniteExtension

/-! # Uniform finite extensions for families with a discrete grade

The candidate family may have many entries at each exponent.  A single
cutoff survives adjoining any fixed finite set, uniformly over all
choices of one entry at each of the distinct candidate exponents.
-/

namespace BinomialPowerSums.GradedUniformFiniteExtension
open Set Finset
noncomputable section
set_option maxHeartbeats 600000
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
theorem matroid_uniform_extension {α : Type*} [DecidableEq α] (height : α → ℕ) (M : Matroid α)
    (hM : ∀ k : ℕ,∃ N : ℕ,∀ t : Finset α,t.card ≤ k →
      (Set.InjOn height (t : Set α)) → (∀ i ∈ t,N ≤ height i) → M.Indep (t : Set α))
    (s : Finset α) (hs : M.Indep (s : Set α)) (n : ℕ) :
    ∃ N : ℕ,(∀ i ∈ s,height i < N) ∧ ∀ t : Finset α,t.card ≤ n →
      (Set.InjOn height (t : Set α)) → (∀ i ∈ t,N ≤ height i) → M.Indep ((s ∪ t : Finset α) : Set α) := by
  classical
  obtain ⟨N₀,hN₀⟩ := hM (n*(s.card+1))
  by_contra h
  have hbad (N : ℕ) : ∃ t : Finset α,t.card ≤ n ∧ Set.InjOn height (t : Set α) ∧
      (∀ i ∈ t,N ≤ height i) ∧ ¬ M.Indep ((s ∪ t : Finset α) : Set α) := by
    have h' : ¬ ∀ t : Finset α,t.card ≤ n → Set.InjOn height (t : Set α) →
        (∀ i ∈ t,max N (s.sup height+1) ≤ height i) →
          M.Indep ((s ∪ t : Finset α) : Set α) := by
      intro hall
      apply h
      refine ⟨max N (s.sup height+1),?_,hall⟩
      intro i hi
      have hi' : height i ≤ s.sup height := Finset.le_sup (f:=height) hi
      omega
    push Not at h'
    obtain ⟨t,ht,hinj,hT,hdep⟩ := h'
    exact ⟨t,ht,hinj,fun i hi ↦ (le_max_left _ _).trans (hT i hi),hdep⟩
  have blocks (k : ℕ) : ∃ t : Finset α,t.card ≤ n*k ∧ Set.InjOn height (t : Set α) ∧
      (∀ i ∈ t,N₀ ≤ height i) ∧ Disjoint s t ∧
      rank M (s ∪ t)+k ≤ s.card+t.card := by
    induction k with
    | zero =>
      refine ⟨∅,by simp,by simp,by simp,by simp,?_⟩
      simpa using (rank_eq_card M hs).le
    | succ k ih =>
      obtain ⟨t,ht,htinj,hT,hst,hr⟩ := ih
      obtain ⟨u,hu,huinj,hU,hdep⟩ := hbad (max N₀ ((s ∪ t).sup height+1))
      have hdu : Disjoint (s ∪ t) u := by
        apply Finset.disjoint_left.mpr
        intro i hi hui
        have hi' : height i ≤ (s ∪ t).sup height := Finset.le_sup (f:=height) hi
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
      refine ⟨t ∪ u,?_,?_,?_,Finset.disjoint_union_right.mpr ⟨hst,hsu⟩,?_⟩
      · rw [Finset.card_union_of_disjoint htu]
        rw [Nat.mul_succ]
        omega
      · intro i hi j hj he
        rcases Finset.mem_union.mp hi with hit|hiu
        · rcases Finset.mem_union.mp hj with hjt|hju
          · exact htinj hit hjt he
          · have hi' : height i ≤ (s ∪ t).sup height :=
              Finset.le_sup (f:=height) (Finset.mem_union_right s hit)
            have hj' := hU j hju
            omega
        · rcases Finset.mem_union.mp hj with hjt|hju
          · have hj' : height j ≤ (s ∪ t).sup height :=
              Finset.le_sup (f:=height) (Finset.mem_union_right s hjt)
            have hi' := hU i hiu
            omega
          · exact huinj hiu hju he
      · intro i hi
        rcases Finset.mem_union.mp hi with hit|hiu
        · exact hT i hit
        · exact (le_max_left _ _).trans (hU i hiu)
      · rw [Finset.card_union_of_disjoint htu]
        omega
  obtain ⟨t,ht,hinj,hT,_,hr⟩ := blocks (s.card+1)
  have hi := hN₀ t ht hinj hT
  have hle := rank_mono M (s:=t) (t:=s ∪ t) Finset.subset_union_right
  rw [rank_eq_card M hi] at hle
  omega

section Algebraic

variable {K E α : Type*} [Field K] [Field E] [Algebra K E]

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

/-- One cutoff retains any fixed finite independent family, uniformly
over all choices of candidates at distinct grades. -/
theorem uniform_joint_finite (height : α → ℕ) (f : α → E)
    (hf : ∀ m : ℕ,∃ N : ℕ,∀ t : Fin m → α,Function.Injective (height ∘ t) →
      (∀ i,N ≤ height (t i)) → AlgebraicIndependent K (fun i ↦ f (t i)))
    {ι : Type*} [Finite ι] (g : ι → E) (hg : AlgebraicIndependent K g) (n : ℕ) :
    ∃ N : ℕ,∀ t : Fin n → α,Function.Injective (height ∘ t) →
      (∀ i,N ≤ height (t i)) →
        AlgebraicIndependent K (Sum.elim (fun i ↦ f (t i)) g) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let v : α ⊕ ι → E := Sum.elim f g
  let grade : α ⊕ ι → ℕ := Sum.elim (fun a ↦ height a+1) (fun _ ↦ 0)
  let M := (AlgebraicIndependent.matroid K E).comap v
  choose C hC using hf
  have hM : ∀ k : ℕ,∃ N : ℕ,∀ u : Finset (α ⊕ ι),u.card ≤ k →
      Set.InjOn grade (u : Set (α ⊕ ι)) → (∀ z ∈ u,N ≤ grade z) →
        M.Indep (u : Set (α ⊕ ι)) := by
    intro k
    let N := ∑ m ∈ Finset.range (k+1),C m
    refine ⟨N+1,fun u hu hinj hU ↦ ?_⟩
    have hleft (z : u) : ∃ a : α,z.val=Sum.inl a := by
      cases hz : z.val with
      | inl a => exact ⟨a,rfl⟩
      | inr i =>
        have hh := hU z.val z.property
        rw [hz] at hh
        change N+1 ≤ 0 at hh
        omega
    choose a ha using hleft
    let e : u ≃ Fin u.card := u.equivFin
    have ht : Function.Injective (fun i ↦ height (a (e.symm i))) := by
      intro i j hij
      change height (a (e.symm i))=height (a (e.symm j)) at hij
      apply e.symm.injective
      apply Subtype.ext
      apply hinj (e.symm i).property (e.symm j).property
      rw [ha (e.symm i),ha (e.symm j)]
      change height (a (e.symm i))+1=height (a (e.symm j))+1
      omega
    have hbound : C u.card ≤ N :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have hmin (i : Fin u.card) : C u.card ≤ height (a (e.symm i)) := by
      have hh := hU (e.symm i).val (e.symm i).property
      rw [ha (e.symm i)] at hh
      change N+1 ≤ height (a (e.symm i))+1 at hh
      omega
    have hi := (hC u.card (fun i ↦ a (e.symm i)) ht hmin).comp e e.injective
    apply (comap_indep_iff v (u : Set (α ⊕ ι))).mpr
    change AlgebraicIndependent K (fun z : u ↦ v z.val)
    convert hi using 1
    funext z
    change v z.val=f (a (e.symm (e z)))
    rw [Equiv.symm_apply_apply,ha z]
    rfl
  let s : Finset (α ⊕ ι) := Finset.univ.image Sum.inr
  have hs : M.Indep (s : Set (α ⊕ ι)) := by
    have hright (z : s) : ∃ i : ι,z.val=Sum.inr i := by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp z.property
      exact ⟨i,hi.symm⟩
    choose a ha using hright
    have ha_inj : Function.Injective a := by
      intro i j hij
      apply Subtype.ext
      rw [ha i,ha j,hij]
    apply (comap_indep_iff v (s : Set (α ⊕ ι))).mpr
    change AlgebraicIndependent K (fun z : s ↦ v z.val)
    convert hg.comp a ha_inj using 1
    funext z
    change v z.val=g (a z)
    rw [ha z]
    rfl
  obtain ⟨N,_,hN⟩ := matroid_uniform_extension grade M hM s hs n
  refine ⟨N,fun t ht hT ↦ ?_⟩
  let u : Finset (α ⊕ ι) := Finset.univ.image (fun i ↦ Sum.inl (t i))
  have hu : u.card ≤ n := (Finset.card_image_le).trans (by simp)
  have huinj : Set.InjOn grade (u : Set (α ⊕ ι)) := by
    intro x hx y hy he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    have hij : i=j := by
      apply ht
      change height (t i)+1=height (t j)+1 at he
      change height (t i)=height (t j)
      omega
    rw [hij]
  have hU (z : α ⊕ ι) (hz : z ∈ u) : N ≤ grade z := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    change N ≤ height (t i)+1
    exact (hT i).trans (Nat.le_succ _)
  have hi := (comap_indep_iff v ((s ∪ u : Finset (α ⊕ ι)) : Set (α ⊕ ι))).mp
    (hN u hu huinj hU)
  let b : Fin n ⊕ ι → α ⊕ ι := Sum.map t id
  have hb : Function.Injective b := by
    rintro (i|i) (j|j) he
    · apply congrArg Sum.inl
      apply ht
      exact congrArg height (Sum.inl.inj he)
    · change Sum.inl (t i)=Sum.inr j at he
      cases he
    · change Sum.inr i=Sum.inl (t j) at he
      cases he
    · exact congrArg Sum.inr (Sum.inr.inj he)
  have hm (z : Fin n ⊕ ι) : b z ∈ s ∪ u := by
    cases z with
    | inl i =>
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    | inr i =>
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  let a : Fin n ⊕ ι → (s ∪ u : Finset (α ⊕ ι)) := fun z ↦ ⟨b z,hm z⟩
  have ha : Function.Injective a := by
    intro i j hij
    exact hb (congrArg Subtype.val hij)
  convert hi.comp a ha using 1
  funext z
  cases z <;> rfl

/-- The same uniform cutoff principle holds after adjoining any fixed
finite set of ambient field elements, whether or not independent. -/
theorem uniform_over_finite_adjoin (height : α → ℕ) (f : α → E)
    (hf : ∀ m : ℕ,∃ N : ℕ,∀ t : Fin m → α,Function.Injective (height ∘ t) →
      (∀ i,N ≤ height (t i)) → AlgebraicIndependent K (fun i ↦ f (t i)))
    (s : Set E) (hs : s.Finite) (n : ℕ) :
    ∃ N : ℕ,∀ t : Fin n → α,Function.Injective (height ∘ t) →
      (∀ i,N ≤ height (t i)) →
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
  obtain ⟨N,hN⟩ := uniform_joint_finite height f hf (fun i : b ↦ (i : E)) hb'.1 n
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
end BinomialPowerSums.GradedUniformFiniteExtension

