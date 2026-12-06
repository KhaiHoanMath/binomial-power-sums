import BinomialPowerSums.CartierCrossingCochainResidue
import BinomialPowerSums.CrossingWeightDifferential

/-! # The local Poincaré residue chain isomorphism on every intersection -/
namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham LogBoundary CrossingResidue
open scoped ExteriorAlgebra Classical
universe v
variable {K A S J : Type v} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}
variable (p : A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
variable (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J→A) (u : J→Sˣ)
variable (hr : ∀ i,algebraMap A S (r i)=(u i:S)) (hdt : ∀j,b (normal j)=D K A (r j))
local notation "B" => logBasis p normal b u
local notation "t" => chartFactor normal r

private theorem face_is_marked {d w q:ℕ} (g : FaceWedge d w q) :
    ∃ (s : Fin (w+q) ↪o Fin d) (T : SlotFamily (w+q) w),g =
      ⟨⟨T.1.map s.toEmbedding,(Finset.card_map _).trans T.2.2⟩,survivorWedge s T.1 T.2.2⟩ := by
  obtain ⟨⟨s,⟨U,hU⟩⟩,he⟩ := (markedWedgeEquiv d w q).surjective (faceWedgeEquiv d w q g)
  exact ⟨s,⟨U,Finset.subset_univ _,hU⟩,(faceWedgeEquiv d w q).injective (he.symm.trans (marked_as_face s U hU))⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
/-- The p-th weight residue is an isomorphism of complexes, with the
ordinary shift sign on each p-fold intersection, in every form degree. -/
theorem gradedFaceForms_chain (hinj : Function.Injective (algebraMap A S))
    (hcB : ∀ i j, Function.Commute (frameDerivative B i) (frameDerivative B j)) {w q:ℕ}
    (ht : ∀s : Fin (w+1+q) ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1))
    (ht' : ∀s : Fin (w+1+(q+1)) ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1))
    (α : ExteriorGrade (K:=K) A u (w+1+q) w) (T : ActiveFace (components normal) (w+1)) :
    gradedFaceForms p normal b r u hr hdt hinj w (q+1) ht' (exteriorGradeD B hcB u (w+1+q) w α) T =
      (-1:ℤ)^(w+1) • frameExteriorD (orderedFaceCoframe t T.1.1 b (fun i hi => factor_normal normal b r hdt i (T.2 hi))) q
        (gradedFaceForms p normal b r u hr hdt hinj w q ht α T) := by
  obtain ⟨x,c,rfl,hc⟩ := residue_representative p normal b r u hr hdt hinj (w+1+q) w ht α
  rw [exteriorGradeD_mk]
  let y : weight (K:=K) (A:=A) u (w+1+(q+1)) (w+1) :=
    ⟨frameExteriorD B (w+1+q) x.1,exteriorD_weight B hcB u (w+1+q) (w+1) x.2⟩
  have hz (g : FaceWedge d (w+1) (q+1)) (hg : g.1.1⊆components normal) :
      let η := (faceExteriorCoframe t g.1.1 b (fun i hi => factor_normal normal b r hdt i (hg hi)) (q+1)).equivFun
      η (gradedFaceForms p normal b r u hr hdt hinj w (q+1) ht' (Submodule.Quotient.mk y) ⟨g.1,hg⟩) g.2 =
        (-1:ℤ)^(w+1) • η (frameExteriorD (orderedFaceCoframe t g.1.1 b (fun i hi => factor_normal normal b r hdt i (hg hi))) q
          (gradedFaceForms p normal b r u hr hdt hinj w q ht (Submodule.Quotient.mk x) ⟨g.1,hg⟩)) g.2 := by
    obtain ⟨s,U,rfl⟩ := face_is_marked g
    exact gradedFaceForms_d_on_wedge p normal b r u hr hdt hinj ht ht' x y rfl c hc s U hg
  apply (faceExteriorCoframe t T.1.1 b (fun i hi => factor_normal normal b r hdt i (T.2 hi)) (q+1)).equivFun.injective
  funext l
  rw [map_zsmul,Pi.smul_apply]
  exact hz ⟨T.1,l⟩ T.2

end
end BinomialPowerSums.CartierCrossing
