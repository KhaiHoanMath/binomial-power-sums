import BoundaryStrata
import BinomialPowerSums.ResolvedComplementMorphisms

/-! # The resolved open stratum over its original parameter field -/
namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory RelativeTopDeRham
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [CharZero k] {t c : ℕ}
variable (B : MvPolynomial (Index t c) k) (v : Fin c → Option Bool)
variable (hB : restrictPolynomial v B ≠ 0)
private abbrev g := ProjectivePolynomialChart.structureMap (Option (FreeIndex t v)) k

/-- A choice of a proper boundary resolution for the original face ring. -/
def faceModel : ResolvedOpen (faceProjectiveInclusion B v) (g (k := k) (t := t) v) := by
  have := (face_smoothProperCompactification B v hB).2.1
  exact resolvedOpen _ _

/-- The actual open immersion of the spectrum of the quotient face ring. -/
def stratumMap : Spec (.of (OpenRing B ⧸ faceIdeal B (selectedFaces v))) ⟶
    (faceModel B v hB).sequence.last := by
  have := (faceModel B v hB).unchanged
  exact liftedOpen (faceProjectiveInclusion B v) (faceModel B v hB).sequence.composite

theorem stratumMap_isOpenImmersion : IsOpenImmersion (stratumMap B v hB) := by
  have := (faceModel B v hB).unchanged
  unfold stratumMap
  infer_instance

theorem stratumMap_over :
    stratumMap B v hB ≫ (faceModel B v hB).toBase =
      Spec.map (CommRingCat.ofHom (algebraMap k (OpenRing B ⧸ faceIdeal B (selectedFaces v)))) := by
  have := (faceModel B v hB).unchanged
  change liftedOpen _ _ ≫ _ ≫ _ = _
  rw [liftedOpen_over_assoc]
  exact (face_smoothProperCompactification B v hB).2.2.2.2

/-- The intersection with each affine open of the resolved ambient is affine. -/
theorem stratumMap_affine : IsAffineHom (stratumMap B v hB) := by
  have := (faceModel B v hB).unchanged
  have := (faceModel B v hB).proper
  exact liftedOpen_affine _ _ (faceModel B v hB).toBase

end
end BinomialPowerSums.BoundaryResolution
