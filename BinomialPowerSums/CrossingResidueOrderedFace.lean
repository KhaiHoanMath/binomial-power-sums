import BinomialPowerSums.CrossingResidueReindex
import BinomialPowerSums.CrossingNormalFirstDeletion

/-! # Ordered coordinates of each residue face

The complement positions in a marked wedge, in their original order,
are the actual basis directions of the corresponding Kähler quotient.
This identifies the sorting equivalence with its pointwise enumeration. -/
namespace BinomialPowerSums.CrossingResidue
noncomputable section
open scoped Classical
variable {d w q : ℕ}

/-- Enumeration of the complement of the marked positions by the second
block of the normal-first permutation. -/
theorem normalFirst_survives (T : Finset (Fin (w+q))) (hT : T.card=w) {j : Fin (w+q)} :
    j∉T ↔ ∃i:Fin q, normalFirst T hT (Fin.natAdd w i)=j := by
  constructor
  · intro hj
    obtain ⟨v,rfl⟩ := (normalFirst T hT).surjective j
    refine Fin.addCases (motive:=fun i : Fin (w+q) => normalFirst T hT i∉T → ∃k:Fin q,
      normalFirst T hT (Fin.natAdd w k)=normalFirst T hT i)
      (fun i h => (h (normalFirst_left T hT i)).elim) (fun i _ => ⟨i,rfl⟩) v hj
  · rintro ⟨i,rfl⟩
    exact normalFirst_right T hT i

/-- The sorted tangent tuple in the genuine surviving ambient directions. -/
def survivorWedge (s : Fin (w+q) ↪o Fin d) (T : Finset (Fin (w+q))) (hT : T.card=w) :
    Fin q ↪o Survivor (T.map s.toEmbedding) :=
  OrderEmbedding.ofStrictMono (fun i : Fin q => ⟨s (normalFirst T hT (Fin.natAdd w i)), by
    intro hi
    obtain ⟨j,hj,e⟩ := Finset.mem_map.mp hi
    exact normalFirst_right T hT i (s.injective e ▸ hj)⟩)
    (fun i j hij => s.strictMono <| by
      simp only [normalFirst,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,
        Sum.map_inr,Equiv.sumCompl_apply_inr]
      have hc : Fintype.card {j : Fin (w+q) // j∉T}=q := by
        rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe,hT]; omega
      exact (Fintype.orderIsoFinOfCardEq {j : Fin (w+q) // j∉T} hc).strictMono hij)

/-- In the paired-wedge equivalence, the face directions are enumerated by
the unmarked block of the actual normal-first shuffle. -/
theorem marked_as_face (s : Fin (w+q) ↪o Fin d) (T : Finset (Fin (w+q))) (hT : T.card=w) :
    markedWedgeEquiv d w q ⟨s,⟨T,hT⟩⟩ =
      faceWedgeEquiv d w q ⟨⟨T.map s.toEmbedding,(Finset.card_map _).trans hT⟩,survivorWedge s T hT⟩ := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rfl
  change (Finset.univ\T).map s.toEmbedding =
    (Set.powersetCard.ofFinEmbEquiv (survivorWedge s T hT)).1.map (Function.Embedding.subtype _)
  ext j
  constructor
  · intro hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨i,rfl⟩ := (normalFirst_survives T hT).1 (Finset.mem_sdiff.mp ha).2
    apply Finset.mem_map.mpr
    exact ⟨survivorWedge s T hT i,(Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ _).2 ⟨i,rfl⟩,rfl⟩
  · intro hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨i,rfl⟩ := (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ _).1 ha
    exact Finset.mem_map.mpr ⟨_,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,normalFirst_right T hT i⟩,rfl⟩

end
end BinomialPowerSums.CrossingResidue
