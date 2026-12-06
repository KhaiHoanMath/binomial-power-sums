import BinomialPowerSums.CrossingResidueOrderedFace

/-! # Normalization of the ordered normal block

The normal-first shuffle induces the unique increasing enumeration of
the given component set. Thus a marked ambient wedge obtained by sorting
a face test carries exactly its prescribed component labels. -/
namespace BinomialPowerSums.CrossingResidue
noncomputable section
open scoped Classical
variable {d p q : ℕ}

theorem normalFirst_marked (T : Finset (Fin (p+q))) (hT : T.card=p) {j:Fin (p+q)} :
    j∈T ↔ ∃ i:Fin p, normalFirst T hT (Fin.castAdd q i)=j := by
  constructor
  · intro hj
    obtain ⟨k,rfl⟩ := (normalFirst T hT).surjective j
    refine Fin.addCases (motive:=fun k : Fin (p+q) => normalFirst T hT k∈T →
      ∃ i : Fin p,normalFirst T hT (Fin.castAdd q i)=normalFirst T hT k)
      (fun i _ => ⟨i,rfl⟩) (fun i h => (normalFirst_right T hT i h).elim) k hj
  · rintro ⟨i,rfl⟩
    exact normalFirst_left T hT i

def normalWedge (s : Fin (p+q) ↪o Fin d) (T : Finset (Fin (p+q))) (hT : T.card=p) :
    Fin p ↪o Fin d :=
  OrderEmbedding.ofStrictMono (fun i => s (normalFirst T hT (Fin.castAdd q i))) (fun i j hij =>
    s.strictMono <| by
      simp only [normalFirst,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,Equiv.sumCongr_apply,
        Sum.map_inl,Equiv.sumCompl_apply_inl]
      exact (Fintype.orderIsoFinOfCardEq {j : Fin (p+q) // j∈T} ((Fintype.card_coe T).trans hT)).strictMono hij)

theorem normalWedge_support (s : Fin (p+q) ↪o Fin d) (T : Finset (Fin (p+q))) (hT : T.card=p) :
    (Set.powersetCard.ofFinEmbEquiv (normalWedge s T hT)).1=T.map s.toEmbedding := by
  ext j
  change j ∈ Set.powersetCard.ofFinEmbEquiv (normalWedge s T hT) ↔ _
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,Finset.mem_map]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,normalFirst_left T hT i,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨i,rfl⟩ := (normalFirst_marked T hT).1 hk
    exact ⟨i,rfl⟩

theorem normalWedge_eq (s : Fin (p+q) ↪o Fin d) (T : Finset (Fin (p+q))) (hT : T.card=p)
    (h : Fin p ↪o Fin d) (he : T.map s.toEmbedding=(Set.powersetCard.ofFinEmbEquiv h).1) :
    normalWedge s T hT=h :=
  Set.powersetCard.ofFinEmbEquiv.injective (Subtype.ext ((normalWedge_support s T hT).trans he))

end
end BinomialPowerSums.CrossingResidue
