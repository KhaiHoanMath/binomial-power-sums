import BinomialPowerSums.ClosedStratumParameter
import BinomialPowerSums.ClosedStratumDirectImage
import BinomialPowerSums.BasisComplexOperations

/-! # The Katz–Oda sequence of a closed stratum on the ambient space

The absolute and relative complexes are the actual direct images of
the corresponding de Rham complexes. Conjugating the arrows of the
Katz–Oda sequence gives the prescribed maps of sections, including the
canonical identification of the kernel with a signed delay.
-/

namespace BinomialPowerSums.ClosedForms
open CategoryTheory Opposite AlgebraicGeometry UniversalExterior
open ParameterCotangent
noncomputable section
local notation "K" => RatFunc ℚ
variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (I : X.IdealSheafData)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500

private abbrev J := DerivedOpenDirectImage.direct ℚ I.subschemeι.base
private abbrev L := (J I).mapHomologicalComplex (.up ℕ)
private abbrev V := SchemeForms.regularAlgebras (I.subschemeι ≫ p)

/-- Relative direct image considered as a complex of rational sheaves. -/
abbrev lowerComplex :=
  ((restrictVectorSheaves ℚ K (TopCat.of X)).mapHomologicalComplex (.up ℕ)).obj
    (directComplex p I)

private def relIso :
    (L I).obj (relativeOverBase (k := ℚ) (V p I)) ≅ lowerComplex p I :=
  (L I).mapIso (relativeOverBaseIso (k := ℚ) (V p I))

private def absIso :
    directComplex (absoluteStructure p ℚ) I ≅ (L I).obj (katzOdaSequence (V p I)).X₂ :=
  (L I).mapIso (algebraPresheafComplexIso (stratumBaseIso p I))

private def kerIso :
    (L I).obj (katzOdaSequence (V p I)).X₁ ≅ degreeDelay (lowerComplex p I) :=
  BasisSheafification.mapDelayIso (J I) (relIso p I)

/-- Wedge with dz after direct image. -/
def insert : degreeDelay (lowerComplex p I) ⟶ directComplex (absoluteStructure p ℚ) I :=
  (kerIso p I).inv ≫ (L I).map (katzOdaSequence (V p I)).f ≫ (absIso p I).inv

/-- Projection to relative forms after direct image. -/
def project : directComplex (absoluteStructure p ℚ) I ⟶ lowerComplex p I :=
  (absIso p I).hom ≫ (L I).map (katzOdaSequence (V p I)).g ≫ (relIso p I).hom

theorem insert_f (W : X.Opens) (q : ℕ) :
    ((insert p I).f (q+1)).hom.app (op W) = sectionInsert p I W q := rfl

theorem project_f (W : X.Opens) (q : ℕ) :
    ((project p I).f q).hom.app (op W) = sectionProject p I W q := rfl

theorem insert_project : insert p I ≫ project p I = 0 := by
  rw [insert, project, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← (L I).map_comp_assoc, ShortComplex.zero, (L I).map_zero, Limits.zero_comp, Limits.comp_zero]

/-- The ambient sequence in the models used for residue. -/
def sequence := ShortComplex.mk (insert p I) (project p I) (insert_project p I)

/-- Identification with the direct image of the original Katz–Oda sequence. -/
def sequenceIso : sequence p I ≅
    (katzOdaSequence (SchemeForms.regularAlgebras (I.subschemeι ≫ p))).map
      ((DerivedOpenDirectImage.direct ℚ I.subschemeι.base).mapHomologicalComplex (.up ℕ)) := by
  refine ShortComplex.isoMk (kerIso p I).symm (absIso p I) (relIso p I).symm ?_ ?_
  · change _ = insert p I ≫ (absIso p I).hom
    simp only [insert, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · change _ = project p I ≫ (relIso p I).inv
    simp only [project, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl

theorem sequenceIso_shift (q : ℕ) :
    (sequenceIso p I).hom.τ₁.f (q+1) = (sequenceIso p I).hom.τ₃.f q := rfl

theorem sequenceIso_relative :
    (sequenceIso p I).hom.τ₃ =
      (L I).map (relativeOverBaseIso (k := ℚ) (V p I)).inv := rfl

theorem sequence_shortExact [Smooth (I.subschemeι ≫ p)] :
    (sequence p I).ShortExact :=
  ShortComplex.shortExact_of_iso (sequenceIso p I).symm
    (direct_shortExact I.subschemeι.base I.subschemeι.isClosedEmbedding
      (katzOdaSequence_shortExact (I.subschemeι ≫ p)))

end
end BinomialPowerSums.ClosedForms
