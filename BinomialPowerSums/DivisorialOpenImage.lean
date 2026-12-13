import BinomialPowerSums.DivisorialHypercohomology
import BinomialPowerSums.DivisorialOpenImmersion
import BinomialPowerSums.FaceStratumAffineDirectImage
import BinomialPowerSums.UniversalAffineStructure

/-! # Hypercohomology of a logarithmic compactification of an open face

The open immersion identifies the punctured complex with the direct
image of the universal de Rham complex on its source. For a face of a
period block over an affine base, separatedness of the ambient scheme
supplies the derived direct image comparison. -/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace UniversalExterior
open RelativeTopDeRham FaceStratumDeRham
noncomputable section
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of K))
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- Hypercohomology of the logarithmic complex is identified with that of
the universal de Rham complex of the open, provided the ordinary direct
image computes the derived image. -/
def logarithmicOpenHyperIso (j : Y ⟶ X) [IsOpenImmersion j]
    [QuasiIso (fullToPunctured p j.opensRange)]
    [IsIso (AffineDirectImage.comparison j.base (sheafDeRhamComplex (j ≫ p)))] (q : ℤ) :
    hypercohomology (logarithmicComplex p j.opensRange) q ≅
      hypercohomology (sheafDeRhamComplex (j ≫ p)) q :=
  fullToPuncturedHyperIso p j.opensRange q ≪≫
    hypercohomologyIso (puncturedComplexIso p j).hom q ≪≫
    directHypercohomologyIso j.base (sheafDeRhamComplex (j ≫ p)) j.isOpenEmbedding q

variable {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
variable (j : Spec (.of (FaceRing B E)) ⟶ X) [IsOpenImmersion j]

/-- The actual stratum's framed complex is identified with the universal
complex of the restricted structure morphism. -/
def openFaceComplexIso (h : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing B E)))) :
    sheafDeRhamComplex (j ≫ p) ≅ stratumSheafComplex B E :=
  eqToIso (congrArg sheafDeRhamComplex h) ≪≫ faceStructureComplexIso B E

/-- For the open face itself, the only comparison left to check is the
logarithmic inclusion. Direct image acyclicity follows from separatedness
over the parameter field and the affine face coframe. -/
def logarithmicFaceHyperIso [IsSeparated p]
    (h : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing B E))))
    [QuasiIso (fullToPunctured p j.opensRange)] (q : ℤ) :
    hypercohomology (logarithmicComplex p j.opensRange) q ≅
      AffineRegular.hypercohomology (stratumSheafComplex B E) q := by
  let e := openFaceComplexIso p B E j h
  let e' : AffineDirectImage.bounded (sheafDeRhamComplex (j ≫ p)) ≅
      AffineDirectImage.bounded (stratumSheafComplex B E) :=
    ObjectProperty.isoMk _ ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso e)
  have : IsIso (AffineDirectImage.comparison j.base (sheafDeRhamComplex (j ≫ p))) :=
    (NatTrans.isIso_app_iff_of_iso
      (AffineDirectImage.image (K := K) j.base).rightDerivedFunctorPlusUnit
      ((HomotopyCategory.Plus.quotient _).mapIso e')).mpr
        (AffineDirectImage.isIso_stratum_directImage_over_affine B E j p)
  exact logarithmicOpenHyperIso p j q ≪≫ hypercohomologyIso e.hom q

end
end BinomialPowerSums.DivisorialLog
