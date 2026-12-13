import BinomialPowerSums.CrossingResidueFaceLift

/-! # The residue of a lifted family of coefficients

After grouping by face, each coordinate in the exterior Kähler basis is
the image in the face ring of the oriented lift. The computation uses the
same increasing order of the surviving directions in every degree. -/
namespace BinomialPowerSums.CrossingResidue
noncomputable section
open ProductLogResidue.SplitLaurent RelativeTopDeRham KaehlerDifferential
open scoped Classical ExteriorAlgebra
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] {d w q : ℕ}

def faceClasses (t : Fin d → A) (c : (s : Fin (w+q) ↪o Fin d) → SlotFamily (w+q) w → A)
    (s : Fin (w+q) ↪o Fin d) (T : SlotFamily (w+q) w) :=
  Ideal.Quotient.mk (faceIdeal (fun i => t (s i)) T.1) (c s T)

theorem groupFaceForms_coordinates (t : Fin d → A) (N : Finset (Fin d))
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (ht : ∀ i∉N, t i=1) (hb : ∀ i∈N, b i=D K A (t i))
    (c : (s : Fin (w+q) ↪o Fin d) → SlotFamily (w+q) w → A)
    (T : ActiveFace N w) (s : Fin q ↪o Survivor T.1.1) :
    (faceExteriorCoframe t T.1.1 b (fun i hi => hb i (T.2 hi)) q).equivFun
        (groupFaceForms t N b ht hb w q (faceClasses t c) T) s =
      algebraMap A (FaceRing t T.1.1) (faceLift c ⟨T.1,s⟩) := by
  let B := faceExteriorCoframe t T.1.1 b (fun i hi => hb i (T.2 hi)) q
  let F := fun p : ResiduePair d w q => FaceRing t p.1.1
  let m := LinearEquiv.piCongrLeft A F (markedWedgeEquiv d w q)
  let f := LinearEquiv.piCongrLeft A F (faceWedgeEquiv d w q)
  let a : (p : MarkedWedge d w q) → F (markedWedgeEquiv d w q p) := fun p =>
    (Equiv.Perm.sign (normalFirst p.2.1 p.2.2) : ℤ) •
      (algebraMap A (FaceRing t (p.2.1.map p.1.toEmbedding)) (c p.1 ⟨p.2.1,Finset.subset_univ _, p.2.2⟩))
  let g := fun p : ResiduePair d w q => algebraMap A (F p) (faceLift c ((faceWedgeEquiv d w q).symm p))
  have hm : m a = g := by
    apply m.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext p
    change a p = g (markedWedgeEquiv d w q p)
    change a p = algebraMap A (F (markedWedgeEquiv d w q p)) (faceLift c (normalFace d w q p))
    rw [faceLift_normalFace c p.1 ⟨p.2.1,Finset.subset_univ _,p.2.2⟩,map_zsmul]
    rfl
  change B.equivFun (B.equivFun.symm (fun j => f.symm (m a) ⟨T.1,j⟩)) s = _
  erw [LinearEquiv.apply_symm_apply,hm]
  change algebraMap A (FaceRing t T.1.1)
    (faceLift c ((faceWedgeEquiv d w q).symm (faceWedgeEquiv d w q ⟨T.1,s⟩))) = _
  rw [Equiv.symm_apply_apply]

/-- Numbering surviving directions by their increasing order does not
change the coefficient of an ordered wedge. -/
theorem faceCoordinates_ordered (t : Fin d → A) (T : Finset (Fin d))
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (hb : ∀ i∈T, b i=D K A (t i))
    (x : ⋀[FaceRing t T]^q Ω[FaceRing t T⁄K])
    (s : Fin q ↪o Fin (Fintype.card (Survivor T))) :
    formCoordinates (orderedFaceCoframe t T b hb) q x s =
    (faceExteriorCoframe t T b hb q).equivFun x (s.trans (survivorOrder T).toOrderEmbedding) := by
  let C := orderedFaceCoframe t T b hb
  let B := (C.exteriorPower q).reindex Set.powersetCard.ofFinEmbEquiv.symm
  let B' := faceExteriorCoframe t T b hb q
  let e := (survivorOrder T).toOrderEmbedding
  let L := (LinearMap.proj s).comp B.equivFun.toLinearMap
  let R := (LinearMap.proj (s.trans e)).comp B'.equivFun.toLinearMap
  have he : L = R := by
    apply B.ext
    intro j
    have hB : B j = B' (j.trans e) := by
      simp only [B,B',C,faceExteriorCoframe,orderedFaceCoframe,Module.Basis.reindex_apply,
        Equiv.symm_symm,exteriorPower.basis_apply,exteriorPower.ιMulti_family,
        Equiv.symm_apply_apply, Function.comp_def]
      rfl
    have hj : j.trans e = s.trans e ↔ j=s := by
      constructor
      · intro h
        exact DFunLike.ext _ _ (fun i => e.injective (DFunLike.congr_fun h i))
      · exact fun h => h ▸ rfl
    change B.equivFun (B j) s = B'.equivFun (B j) (s.trans e)
    rw [B.equivFun_self,hB,B'.equivFun_self,hj]
  exact LinearMap.congr_fun he x

end
end BinomialPowerSums.CrossingResidue
