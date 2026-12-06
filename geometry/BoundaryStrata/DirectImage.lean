import BoundaryStrata.PeriodCohomology
import BinomialPowerSums.FaceStratumDirectSections
import BinomialPowerSums.UniversalAffineStructure

/-! # Ordinary direct image on the resolved compactification

For each nonempty face, the resolution gives an actual affine open immersion
into a scheme proper over the parameter field. The ordinary direct image
of the regular face complex computes its derived direct image. Its
hypercohomology on the ambient scheme identifies with the de Rham
hypercohomology constructed from the structure morphism of the open face.
-/

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory RelativeTopDeRham AffineRegular FaceStratumDeRham
  FaceStratumCech PeriodSubquotient UniversalExterior
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [CharZero k] {t c : ℕ}
variable (B : MvPolynomial (Index t c) k) (v : Fin c → Option Bool)
variable (hB : restrictPolynomial v B ≠ 0)

private abbrev F := stratumSheafComplex B (selectedFaces v)
private abbrev universalF := sheafDeRhamComplex (Spec.map (CommRingCat.ofHom (algebraMap k (FaceRing B (selectedFaces v)))))

/-- The canonical comparison from the ordinary direct image of the
coordinate de Rham complex of the face to its derived direct image. -/
theorem stratumMap_directImage_unit :
    IsIso (AffineDirectImage.comparison (stratumMap B v hB).base (F B v)) := by
  have := stratumMap_affine B v hB
  exact AffineDirectImage.isIso_stratum_directImage B (selectedFaces v) (stratumMap B v hB)

/-- The same statement for the sheafified exterior powers of the
universal Kähler differentials of the actual structure morphism. -/
theorem stratumMap_universal_directImage_unit :
    IsIso (AffineDirectImage.comparison (stratumMap B v hB).base (universalF B v)) := by
  let e := faceStructureComplexIso B (selectedFaces v)
  let e' : AffineDirectImage.bounded (universalF B v) ≅ AffineDirectImage.bounded (F B v) :=
    ObjectProperty.isoMk _ ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso e)
  exact (NatTrans.isIso_app_iff_of_iso
    (AffineDirectImage.image (K := k) (stratumMap B v hB).base).rightDerivedFunctorPlusUnit
    ((HomotopyCategory.Plus.quotient _).mapIso e')).mpr (stratumMap_directImage_unit B v hB)

/-- The ordinary direct image on the resolved proper scheme, regarded as
an object of its derived category. -/
def regularDirectImageObject :=
  ((DerivedOpenDirectImage.direct k (stratumMap B v hB).base).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
    (boundedSectionsInput (F B v))

/-- Hypercohomology on the compactification of the ordinary direct image. -/
def regularDirectImageH (q : ℤ) : ModuleCat.{0} k :=
  (DerivedCategory.homologyFunctor _ q).obj
    (((DerivedOpenDirectImage.sections k _).rightDerivedFunctorPlus.obj (regularDirectImageObject B v hB)).obj)

/-- The ambient hypercohomology of the ordinary direct image identifies
with the universal de Rham hypercohomology of the actual open scheme. -/
def regularDirectImageUniversalIso (q : ℤ) :
    regularDirectImageH B v hB q ≅ hypercohomology (universalF B v) q := by
  have : IsOpenImmersion (stratumMap B v hB) := stratumMap_isOpenImmersion B v hB
  have : IsProper (faceModel B v hB).toBase := (faceModel B v hB).proper
  have : IsSeparated (faceModel B v hB).toBase := inferInstance
  exact AffineDirectImage.directHypercohomologyIso B (selectedFaces v) (stratumMap B v hB)
    (faceModel B v hB).toBase q ≪≫ (faceStructureHyperIso B (selectedFaces v) q).symm

variable [Differential k]

/-- The face connection transported to the cohomology of the universal
complex by its canonical comparison with the affine coframe. -/
def openUniversalConnection (q : ℕ) : Connection k (hypercohomology (universalF B v) q) :=
  (stratumHyperConnection B (selectedFaces v) q).transport (faceStructureHyperIso B (selectedFaces v) q).symm.toLinearEquiv

/-- The connection on the ordinary ambient direct-image cohomology
transported from the open scheme. -/
def regularDirectImageConnection (q : ℕ) : Connection k (regularDirectImageH B v hB q) :=
  (openUniversalConnection B v q).transport (regularDirectImageUniversalIso B v hB q).symm.toLinearEquiv

/-- The inverse comparison carries the transported open connection to the
one on ordinary direct-image cohomology. -/
theorem regularDirectImage_horizontal (q : ℕ) :
    (openUniversalConnection B v q).Horizontal (regularDirectImageConnection B v hB q)
      (regularDirectImageUniversalIso B v hB q).symm.toLinearEquiv.toLinearMap :=
  (openUniversalConnection B v q).transport_horizontal _

end
end BinomialPowerSums.BoundaryResolution
