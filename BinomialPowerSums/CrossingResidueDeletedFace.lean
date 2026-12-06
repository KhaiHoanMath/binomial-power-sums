import BinomialPowerSums.CrossingSignedResidueDifferential

/-! # A deleted survivor direction indexes the same residue stratum -/
namespace BinomialPowerSums.CrossingResidue
noncomputable section
open RelativeTopDeRham ProductLogResidue.SplitLaurent
open scoped Classical
variable {w q d : ℕ}

/-- Every nonzero term of the exterior differential stays on the same
normal stratum and deletes precisely the indicated face direction. -/
theorem marked_omit_as_face (s : Fin (w+(q+1)) ↪o Fin d) (T : SlotFamily (w+(q+1)) w) (ℓ : Fin (q+1)) :
    let k := unmarkedEquiv T.1 T.2.2 ℓ
    let U := omitMarked k.1 T k.2
    markedWedgeEquiv d w q ⟨omitDirection s k.1,⟨U.1,U.2.2⟩⟩ =
      faceWedgeEquiv d w q ⟨⟨T.1.map s.toEmbedding,(Finset.card_map _).trans T.2.2⟩,
        ℓ.succAboveOrderEmb.trans (survivorWedge s T.1 T.2.2)⟩ := by
  let k := unmarkedEquiv T.1 T.2.2 ℓ
  let U := omitMarked k.1 T k.2
  let s' := omitDirection s k.1
  have hv (a : Fin q) : s' (normalFirst U.1 U.2.2 (Fin.natAdd w a)) =
      (survivorWedge s T.1 T.2.2 (ℓ.succAbove a)).1 :=
    congrArg s (normalFirst_survivor_delete T.1 U.1 T.2.2 U.2.2 k.1 ℓ rfl (mem_omitMarked k.1 T k.2) a).symm
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · change U.1.map s'.toEmbedding=T.1.map s.toEmbedding
    have h : U.1.map k.1.succAboveEmb=T.1 := congrArg Subtype.val (insert_omitMarked k.1 T k.2)
    rw [← h,Finset.map_map]
    rfl
  · let L := ℓ.succAboveOrderEmb.trans (survivorWedge s T.1 T.2.2)
    change (Finset.univ\U.1).map s'.toEmbedding = (Set.powersetCard.ofFinEmbEquiv L).1.map (Function.Embedding.subtype _)
    ext j
    constructor
    · intro hj
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨i,rfl⟩ := (normalFirst_survives U.1 U.2.2).1 (Finset.mem_sdiff.mp ha).2
      exact Finset.mem_map.mpr ⟨L i,(Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ _).2 ⟨i,rfl⟩,(hv i).symm⟩
    · intro hj
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨i,rfl⟩ := (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ _).1 ha
      exact Finset.mem_map.mpr ⟨_,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,normalFirst_right U.1 U.2.2 i⟩,hv i⟩

end
end BinomialPowerSums.CrossingResidue
