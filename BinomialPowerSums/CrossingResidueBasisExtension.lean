import BinomialPowerSums.CrossingResidueInsertion
import BinomialPowerSums.CrossingResidueSingleLift

/-! # A normal extension of an ordered tangent basis wedge

In the ordered logarithmic basis the coefficient is the product of the
regularizing factors at the unmarked positions. Reordering to put the
normal slots first contributes the sign of the same residue shuffle. -/

namespace BinomialPowerSums.CrossingResidue
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary
open scoped ExteriorAlgebra Classical
variable {p q d : ℕ}

/-- Place the marked normal indices in increasing order. -/
theorem normalFace_left (s : Fin (p+q) ↪o Fin d) (T : SlotFamily (p+q) p) (i : Fin p) :
    (T.1.map s.toEmbedding).orderEmbOfFin ((Finset.card_map _).trans T.2.2) i =
      s (normalFirst T.1 T.2.2 (Fin.castAdd q i)) := by
  have h₁ (j : Fin p) : s (normalFirst T.1 T.2.2 (Fin.castAdd q j)) ∈ T.1.map s.toEmbedding :=
    Finset.mem_map.mpr ⟨_,normalFirst_left T.1 T.2.2 j,rfl⟩
  have h₂ : StrictMono (fun j : Fin p => s (normalFirst T.1 T.2.2 (Fin.castAdd q j))) := by
    intro i j hij
    apply s.strictMono
    simp only [normalFirst,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl]
    exact (Fintype.orderIsoFinOfCardEq {v : Fin (p+q) // v∈T.1}
      ((Fintype.card_coe _).trans T.2.2)).strictMono hij
  exact congrFun (Finset.orderEmbOfFin_unique _ h₁ h₂).symm i

variable {K A S : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S]
variable (b : Module.Basis (Fin d) A Ω[A⁄K]) (B : Module.Basis (Fin d) S Ω[S⁄K])
    (t : Fin d → A)
    (hB : ∀ i,map K K A S (b i)=algebraMap A S (t i) • B i)

/-- The covectors in the first block are indexed by the ordered normal set. -/
def normalBlock (T : {F : Finset (Fin d) // F.card=p}) : Fin p → Ω[S⁄K] :=
  fun i => B (T.1.orderEmbOfFin T.2 i)

/-- Lift a surviving ordered wedge to the same directions of the ambient frame. -/
def tangentWedge (f : FaceWedge d p q) : ⋀[A]^q Ω[A⁄K] :=
  exteriorPower.ιMulti A q (fun i => b (f.2 i).1)

include hB in
theorem normalWedge_basis (m : MarkedWedge d p q) :
    normalWedge (normalBlock B (normalFace d p q m).1) q (tangentWedge b (normalFace d p q m)) =
      shuffleSign m • (algebraMap A S (monomial (fun j => t (m.1 j)) Finset.univ m.2.1) •
        exteriorPower.ιMulti S (p+q) (fun i => B (m.1 i))) := by
  obtain ⟨s,⟨T,hT⟩⟩ := m
  let U : SlotFamily (p+q) p := ⟨T,Finset.subset_univ _,hT⟩
  rw [normalFace_apply s U,tangentWedge,normalWedge_wedge]
  let F := normalFirst T hT
  let a := fun j => if j ∈ T then (1:S) else algebraMap A S (t (s j))
  let v := fun j => B (s j)
  have h : Fin.append (normalBlock B ⟨T.map s.toEmbedding,(Finset.card_map _).trans hT⟩)
      (fun i => map K K A S (b (survivorWedge s T hT i).1)) =
      (fun j => a j • v j) ∘ F := by
    funext j
    induction j using Fin.addCases with
    | left i =>
      rw [Fin.append_left,Function.comp_apply]
      change B ((U.1.map s.toEmbedding).orderEmbOfFin _ i) = _
      rw [normalFace_left s U i]
      simp only [a,F,normalFirst_left,if_true,one_smul,v]
      rfl
    | right i =>
      rw [Fin.append_right,Function.comp_apply,hB]
      simp only [a,F,normalFirst_right,if_false,v]
      rfl
  have ha : ∏ j, a j = algebraMap A S (monomial (fun j => t (s j)) Finset.univ T) := by
    rw [monomial,map_prod,Finset.sdiff_eq_filter]
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ => by simp [a]
  rw [h,AlternatingMap.map_perm,AlternatingMap.map_smul_univ,ha]
  rfl

end
end BinomialPowerSums.CrossingResidue
