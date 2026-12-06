import Mathlib.Order.Hom.PowersetCard
import Mathlib.Tactic.Tauto

/-! # Sorting the logarithmic and the remaining directions of a wedge -/
namespace BinomialPowerSums.CrossingResidue
open scoped Classical
variable {d w q : ℕ}

/-- An exterior basis wedge together with its marked logarithmic positions. -/
abbrev MarkedWedge (d w q : ℕ) :=
  (Fin (w+q) ↪o Fin d) × {T : Finset (Fin (w+q)) // T.card=w}

/-- The selected components and the disjoint basis directions on their intersection. -/
abbrev ResiduePair (d w q : ℕ) :=
  {p : Finset (Fin d) × Finset (Fin d) // p.1.card=w ∧ p.2.card=q ∧ Disjoint p.1 p.2}

private def separate (p : MarkedWedge d w q) : ResiduePair d w q := by
  let s := p.1.toEmbedding
  let T := p.2.1
  refine ⟨(T.map s,(Finset.univ\T).map s),?_,?_,?_⟩
  · simpa [T] using p.2.2
  · rw [Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have h : T.card=w := p.2.2
    omega
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hy
    exact (Finset.mem_sdiff.mp hj).2 (s.injective he ▸ hi)

private theorem separate_union (p : MarkedWedge d w q) :
    (separate p).1.1 ∪ (separate p).1.2 = Finset.univ.map p.1.toEmbedding := by
  change p.2.1.map _ ∪ (Finset.univ\p.2.1).map _ = Finset.univ.map _
  rw [← Finset.map_union,Finset.union_sdiff_of_subset (Finset.subset_univ _)]

private theorem separate_injective : Function.Injective (separate (d:=d) (w:=w) (q:=q)) := by
  rintro ⟨s,T⟩ ⟨v,U⟩ he
  have hh := congrArg (fun p : ResiduePair d w q => p.1.1 ∪ p.1.2) he
  rw [separate_union,separate_union] at hh
  have hs : s=v := by
    apply Set.powersetCard.ofFinEmbEquiv.injective
    exact Subtype.ext hh
  subst v
  have hT := congrArg (fun p : ResiduePair d w q => p.1.1) he
  exact Prod.ext rfl (Subtype.ext (Finset.map_injective s.toEmbedding hT))

private theorem separate_surjective : Function.Surjective (separate (d:=d) (w:=w) (q:=q)) := by
  rintro ⟨⟨M,L⟩,hm,hl,hd⟩
  let B := M ∪ L
  have hB : B.card=w+q := by rw [Finset.card_union_of_disjoint hd,hm,hl]
  let s := B.orderEmbOfFin hB
  let T := Finset.univ.filter (fun j => s j∈M)
  have himg : Finset.univ.map s.toEmbedding=B := by
    apply Finset.coe_injective
    simp [s]
  have hT : T.map s.toEmbedding=M := by
    ext j
    simp only [T,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · intro hj
      have h : j∈Finset.univ.map s.toEmbedding := himg ▸ Finset.mem_union_left L hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact ⟨i,hj,rfl⟩
  have hc : T.card=w := by rw [← Finset.card_map (f:=s.toEmbedding),hT,hm]
  refine ⟨⟨s,⟨T,hc⟩⟩,Subtype.ext (Prod.ext hT ?_)⟩
  change (Finset.univ\T).map s.toEmbedding=L
  rw [Finset.map_sdiff,himg,hT]
  ext j
  simp only [B,Finset.mem_sdiff,Finset.mem_union]
  have h : j∈M → j∉L := fun hM hL => Finset.disjoint_left.mp hd hM hL
  tauto

/-- An ordered (w+q)-tuple with w marked positions is equivalently a
w-element subset of ambient normal directions and a disjoint q-element
set of remaining differential directions. -/
noncomputable def markedWedgeEquiv (d w q : ℕ) : MarkedWedge d w q ≃ ResiduePair d w q :=
  Equiv.ofBijective separate ⟨separate_injective,separate_surjective⟩

/-- The same data grouped according to the ambient intersection. -/
abbrev FaceWedge (d w q : ℕ) :=
  (T : {F : Finset (Fin d) // F.card=w}) × (Fin q ↪o {i : Fin d // i∉T.1})

private def fromFace (p : FaceWedge d w q) : ResiduePair d w q := by
  let L := (Set.powersetCard.ofFinEmbEquiv p.2).1
  refine ⟨(p.1.1,L.map (Function.Embedding.subtype _)),p.1.2,?_,?_⟩
  · rw [Finset.card_map]
    exact (Set.powersetCard.ofFinEmbEquiv p.2).2
  · rw [Finset.disjoint_left]
    intro i hi hj
    exact (L.property_of_mem_map_subtype hj) hi

private theorem fromFace_injective : Function.Injective (fromFace (d:=d) (w:=w) (q:=q)) := by
  rintro ⟨⟨M,hM⟩,x⟩ ⟨⟨N,hN⟩,y⟩ h
  have hMN : M=N := congrArg (fun p : ResiduePair d w q => p.1.1) h
  subst N
  have hx := congrArg (fun p : ResiduePair d w q => p.1.2) h
  have hy : x=y := Set.powersetCard.ofFinEmbEquiv.injective
    (Subtype.ext (Finset.map_injective (Function.Embedding.subtype _) hx))
  subst y
  rfl

private theorem fromFace_surjective : Function.Surjective (fromFace (d:=d) (w:=w) (q:=q)) := by
  rintro ⟨⟨M,L⟩,hm,hl,hd⟩
  let L' := L.subtype (fun i => i∉M)
  have he : L'.map (Function.Embedding.subtype _)=L :=
    Finset.subtype_map_of_mem fun i hi hM => Finset.disjoint_left.mp hd hM hi
  have hc : L'.card=q := (Finset.card_map (f:=Function.Embedding.subtype _) (s:=L')).symm.trans (congrArg Finset.card he |>.trans hl)
  let y : Set.powersetCard {i : Fin d // i∉M} q := ⟨L',hc⟩
  refine ⟨⟨⟨M,hm⟩,Set.powersetCard.ofFinEmbEquiv.symm y⟩,Subtype.ext (Prod.ext rfl ?_)⟩
  change (Set.powersetCard.ofFinEmbEquiv (Set.powersetCard.ofFinEmbEquiv.symm y)).1.map _=L
  rw [Equiv.apply_symm_apply]
  exact he

/-- Sorting the surviving tangential slots identifies them with a basis
wedge of the quotient cotangent module. -/
noncomputable def faceWedgeEquiv (d w q : ℕ) : FaceWedge d w q ≃ ResiduePair d w q :=
  Equiv.ofBijective fromFace ⟨fromFace_injective,fromFace_surjective⟩

theorem markedWedgeEquiv_normal (p : MarkedWedge d w q) :
    (markedWedgeEquiv d w q p).1.1 = p.2.1.map p.1.toEmbedding := rfl

theorem faceWedgeEquiv_normal (p : FaceWedge d w q) :
    (faceWedgeEquiv d w q p).1.1=p.1.1 := rfl

end BinomialPowerSums.CrossingResidue
