import BinomialPowerSums.CrossingStratumCoframe
import BinomialPowerSums.CrossingResidueOrderedFace

/-! # The exterior differential on an ordered genuine face coframe -/
namespace BinomialPowerSums.CrossingResidue
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham
open scoped Classical ExteriorAlgebra
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] {d : ℕ}
variable (t : Fin d→A) (T : Finset (Fin d)) (b : Module.Basis (Fin d) A Ω[A⁄K]) (hb : ∀i∈T, b i=D K A (t i))

private theorem faceExterior_basis_wedge {q:ℕ} (s : Fin q ↪o Survivor T) :
    faceExteriorCoframe t T b hb q s=exteriorPower.ιMulti (FaceRing t T) q (fun i => faceCoframe t T b hb (s i)) := by
  simp only [faceExteriorCoframe,Module.Basis.reindex_apply,Equiv.symm_symm,exteriorPower.basis_apply,
    exteriorPower.ιMulti_family,Equiv.symm_apply_apply,Function.comp_def]

private theorem faceCoordinates_wedge {q:ℕ} (s : Fin q ↪o Survivor T) (v : Fin q→Ω[FaceRing t T⁄K]) :
    (faceExteriorCoframe t T b hb q).equivFun (exteriorPower.ιMulti (FaceRing t T) q v) s =
      (Matrix.of (fun i j => (faceCoframe t T b hb).coord (s j) (v i))).det := by
  simp only [faceExteriorCoframe,Module.Basis.equivFun_apply,Module.Basis.repr_reindex_apply,
    Equiv.symm_symm,exteriorPower.basis_repr_apply,exteriorPower.ιMultiDual_apply_ιMulti,Equiv.symm_apply_apply]

/-- Passing to the increasing enumeration of the surviving directions
identifies the genuine cotangent coordinates without a permutation sign. -/
theorem faceCoordinates_order {q:ℕ} (x : ⋀[FaceRing t T]^q Ω[FaceRing t T⁄K])
    (s : Fin q ↪o Fin (Fintype.card (Survivor T))) :
    formCoordinates (orderedFaceCoframe t T b hb) q x s =
      (faceExteriorCoframe t T b hb q).equivFun x (s.trans (survivorOrder T).toOrderEmbedding) := by
  let B := faceExteriorCoframe t T b hb q
  rw [← B.sum_repr x]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro l _
  apply congrArg ((B.repr x l) • ·)
  rw [show B l=exteriorPower.ιMulti (FaceRing t T) q (fun i => faceCoframe t T b hb (l i)) from faceExterior_basis_wedge t T b hb l,
    formCoordinates_wedge,faceCoordinates_wedge]
  congr 1
  ext i j
  simp only [Matrix.of_apply,orderedFaceCoframe,Module.Basis.coord_apply,Module.Basis.repr_reindex_apply,
    Equiv.symm_symm]

/-- The ordinary de Rham differential on the face is the alternating
sum of its true surviving coordinate fields. -/
theorem faceExteriorD_coordinates {q:ℕ} (x : ⋀[FaceRing t T]^q Ω[FaceRing t T⁄K])
    (s : Fin (q+1) ↪o Survivor T) :
    (faceExteriorCoframe t T b hb (q+1)).equivFun (frameExteriorD (orderedFaceCoframe t T b hb) q x) s =
      ∑ i : Fin (q+1), (-1:ℤ)^i.val • frameDerivative (orderedFaceCoframe t T b hb) ((survivorOrder T).symm (s i))
        ((faceExteriorCoframe t T b hb q).equivFun x (i.succAboveOrderEmb.trans s)) := by
  let e := survivorOrder T
  let l := s.trans e.symm.toOrderEmbedding
  have h : l.trans e.toOrderEmbedding=s := by ext i; simp [l]
  rw [← h,← faceCoordinates_order t T b hb,frameExteriorD_coords]
  change (∑ i : Fin (q+1), (-1:ℤ)^i.val • frameDerivative (orderedFaceCoframe t T b hb) (l i)
    (formCoordinates (orderedFaceCoframe t T b hb) q x (omitDirection l i))) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [faceCoordinates_order t T b hb]
  simp only [h]
  have ho : (omitDirection l i).trans (survivorOrder T).toOrderEmbedding = i.succAboveOrderEmb.trans s := by
    apply RelEmbedding.ext
    intro j
    exact e.apply_symm_apply (s (i.succAbove j))
  rw [ho]

end
end BinomialPowerSums.CrossingResidue
