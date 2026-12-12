import BinomialPowerSums.CrossingResidueFaceCoordinates
import BinomialPowerSums.UniversalExteriorComparison

/-! # The tangential differential on each residue face

The ambient derivative in a surviving direction descends to the quotient.
Thus a commuting ambient coframe induces a commuting coframe on every
coordinate intersection. In the exterior powers of the actual Kähler
module of a face, the residue differential is the universal one, with
the sign of the shift. -/

namespace BinomialPowerSums.CrossingResidue
noncomputable section
open ProductLogResidue.SplitLaurent RelativeTopDeRham KaehlerDifferential
open scoped Classical ExteriorAlgebra
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] {d w q : ℕ}

theorem faceFields_commute_of_commute (t : Fin d → A) (T : Finset (Fin d))
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (hb : ∀ i∈T, b i=D K A (t i))
    (hc : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (i j : Fin (Fintype.card (Survivor T))) :
    Function.Commute (frameDerivative (orderedFaceCoframe t T b hb) i)
      (frameDerivative (orderedFaceCoframe t T b hb) j) := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change frameDerivative _ i (frameDerivative _ j (algebraMap A (FaceRing t T) a)) =
    frameDerivative _ j (frameDerivative _ i (algebraMap A (FaceRing t T) a))
  rw [faceDerivative_mk,faceDerivative_mk,faceDerivative_mk,faceDerivative_mk,hc _ _ a]

/-- In each genuine face ring, differentiated residue coordinates are the
exterior derivative of the face form with the cohomological shift sign. -/
theorem groupFaceForms_d (t : Fin d → A) (N : Finset (Fin d))
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (ht : ∀ i∉N, t i=1) (hb : ∀ i∈N, b i=D K A (t i))
    (hc : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (c : (s : Fin (w+q) ↪o Fin d) → SlotFamily (w+q) w → A) (T : ActiveFace N w) :
    groupFaceForms t N b ht hb w (q+1) (faceClasses (w:=w) (q:=q+1) t (residueCoefficientD b c)) T =
      (-1:ℤ)^w • deRhamDifferential (A:=K) q (groupFaceForms t N b ht hb w q (faceClasses t c) T) := by
  let hT := fun i hi => hb i (T.2 hi)
  let B := orderedFaceCoframe t T.1.1 b hT
  let R := FaceRing t T.1.1
  let e := (survivorOrder T.1.1).toOrderEmbedding
  let y := groupFaceForms t N b ht hb w q (faceClasses t c) T
  rw [← UniversalExterior.frameExteriorD_eq_universal B (faceFields_commute_of_commute t T.1.1 b hT hc)]
  apply (formCoordinates B (q+1)).injective
  funext s
  rw [map_zsmul,frameExteriorD_coords,Pi.smul_apply,faceCoordinates_ordered,
    groupFaceForms_coordinates,faceLift_d,map_zsmul,map_sum]
  change (-1:ℤ)^w • (∑ i : Fin (q+1), algebraMap A R ((-1:ℤ)^i.val •
    frameDerivative b (survivorOrder T.1.1 (s i)).1 (faceLift c (tangentDelete ⟨T.1,s.trans e⟩ i)))) =
    (-1:ℤ)^w • (∑ i : Fin (q+1), (-1:ℤ)^i.val •
      frameDerivative B (s i) (formCoordinates B q y (omitDirection s i)))
  apply congrArg (((-1:ℤ)^w) • ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,faceCoordinates_ordered,groupFaceForms_coordinates,faceDerivative_mk]
  rfl

end
end BinomialPowerSums.CrossingResidue
