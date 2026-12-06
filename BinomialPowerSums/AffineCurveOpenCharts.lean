import BinomialPowerSums.AffineCurveFormAcyclic
import BinomialPowerSums.DeRhamOpenRestriction
import BinomialPowerSums.AffineDirectImageCharts

/-! # Acyclicity of the two de Rham terms on an actual affine chart -/
namespace BinomialPowerSums.AffineCurveForms
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open AffineRegular AffineCechLifting SchemeForms UniversalExterior AffineDirectImage
open scoped KaehlerDifferential ZeroObject
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (p : X ⟶ Spec (CommRingCat.of K)) (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
variable (hp : j ≫ p = affineStructure K A)
private abbrev g := j.isOpenEmbedding.sheafPullback (ModuleCat.{u} K)
private abbrev S := presheafToSheaf (Opens.grothendieckTopology (PrimeSpectrum.Top A)) (ModuleCat.{u} K)

/-- Regular functions on the open chart are the actual affine structure sheaf of its ring. -/
def openFunctionsIso : (g (K:=K) j).obj (functionsSheaf p) ≅ sectionSheaf K A :=
  openFunctionsSheafIso j p ≪≫ (eqToIso (congrArg functionsSheaf hp)) ≪≫
    (S (K:=K) (A:=A)).mapIso (isoWhiskerRight (affineAlgebrasIso K A)
      (forget₂ (CommAlgCat.{u} K) (AlgCat.{u} K) ⋙ forget₂ (AlgCat.{u} K) (ModuleCat.{u} K))) ≪≫
    (sheafificationIso _ (sectionSheaf K A)).symm

/-- The relative one-form sheaf on this very chart is free of rank one. -/
def openOmegaIso (e : Ω[A⁄K] ≃ₗ[A] A) : (g (K:=K) j).obj (omegaSheaf p) ≅ sectionSheaf K A :=
  openOmegaSheafIso j p ≪≫ (eqToIso (congrArg omegaSheaf hp)) ≪≫
    (S (K:=K) (A:=A)).mapIso (isoWhiskerRight (affineAlgebrasIso K A) (omegaFunctor K)) ≪≫ omegaIso e

/-- The terms of the two-term de Rham complex are acyclic on every
principal cover of every principal affine subopen of the chart. -/
theorem curveTerms_acyclic (e : Ω[A⁄K] ≃ₗ[A] A) :
    ∀ n, AcyclicOnChart j.base j.isOpenEmbedding ((curveComplex p).X n)
  | 0 => acyclicOnPrincipalCovers_of_iso (openFunctionsIso p j hp).symm sectionSheaf_acyclic
  | 1 => acyclicOnPrincipalCovers_of_iso (openOmegaIso p j hp e).symm sectionSheaf_acyclic
  | _+2 => (affineChart_adapted (K:=K) j.base j.isOpenEmbedding).injectives _ (isZero_zero _).injective

end
end BinomialPowerSums.AffineCurveForms
