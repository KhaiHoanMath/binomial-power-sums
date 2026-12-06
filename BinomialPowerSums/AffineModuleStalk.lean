module
public import Mathlib.AlgebraicGeometry.StructureSheaf
import all Mathlib.AlgebraicGeometry.StructureSheaf

/-! # The stalk of the associated module presheaf

This public form of the stalk isomorphism uses Mathlib's explicit
germ-to-fraction and fraction-to-germ maps.
-/
namespace BinomialPowerSums.AffineModuleStalk
open AlgebraicGeometry CategoryTheory
universe u
variable (A : Type u) [CommRing A] (M : Type u) [AddCommGroup M] [Module A M]

public noncomputable def iso (x : PrimeSpectrum A) :
    TopCat.Presheaf.stalk (X := PrimeSpectrum.Top A) (structurePresheafInModuleCat A M) x ≅
      ModuleCat.of A (LocalizedModule x.asIdeal.primeCompl M) :=
  StructureSheaf.stalkIsoₗ A M x

end BinomialPowerSums.AffineModuleStalk
