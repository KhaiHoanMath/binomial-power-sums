import BinomialPowerSums.FaceStratumAffineDirectImage
import BinomialPowerSums.DerivedOpenDirectImage

/-! # Hypercohomology of the open face from its compactification

For an open face embedded in a scheme separated over an affine base,
the ordinary direct image of the de Rham complex has the same derived
global sections as the original complex. Taking cohomology gives the
comparison to the groups used in the ordinary and alternating period
modules.
-/

namespace BinomialPowerSums.AffineDirectImage
open CategoryTheory AlgebraicGeometry Opposite AffineRegular RelativeTopDeRham FaceStratumDeRham
noncomputable section
universe u
variable {K : Type u} [Field K] {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
variable {Y Z : Scheme.{u}} [IsAffine Z] (j : Spec (CommRingCat.of (FaceRing B E)) ⟶ Y) [IsOpenImmersion j]
  (p : Y ⟶ Z) [IsSeparated p]
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

private abbrev F := stratumSheafComplex B E
private abbrev directComplex := ((image (K := K) j.base).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj
  ((HomotopyCategory.Plus.quotient _).obj (bounded (F B E)))

/-- The actual derived-sections isomorphism, obtained from the unit of
the derived direct image and the comparison for its composition with
global sections. -/
def directSectionsIso :
    (DerivedOpenDirectImage.sections K (TopCat.of Y)).rightDerivedFunctorPlus.obj (directComplex B E j) ≅
      derivedSectionsObject (F B E) := by
  letI : (DerivedOpenDirectImage.direct K j.base).PreservesInjectiveObjects :=
    DerivedOpenDirectImage.direct_preserves_injectives K j.base j.isOpenEmbedding
  letI := isIso_stratum_directImage_over_affine B E j p
  exact (DerivedOpenDirectImage.sections K (TopCat.of Y)).rightDerivedFunctorPlus.mapIso
      (asIso (comparison j.base (F B E))) ≪≫
    DerivedOpenDirectImage.comparison K j.base (bounded (F B E))

/-- In every degree, hypercohomology of the ordinary direct image on the
ambient scheme identifies with the actual absolute sheaf hypercohomology
of the affine face. -/
def directHypercohomologyIso (q : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} K) q).obj
      (((DerivedOpenDirectImage.sections K (TopCat.of Y)).rightDerivedFunctorPlus.obj (directComplex B E j)).obj) ≅
      hypercohomology (F B E) q :=
  (DerivedCategory.Plus.ι (C := ModuleCat.{u} K) ⋙ DerivedCategory.homologyFunctor _ q).mapIso
    (directSectionsIso B E j p)

end
end BinomialPowerSums.AffineDirectImage
