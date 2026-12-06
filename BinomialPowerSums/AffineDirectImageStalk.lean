import Mathlib.AlgebraicGeometry.Modules.Tilde
import BinomialPowerSums.AffineModuleStalk

/-! # The stalk of an affine direct image

For a morphism Spec B → Spec A, the stalk at a prime x of the direct image
of an associated module sheaf is the localization of its underlying
A-module at x. In particular x need not belong to the image.
-/

namespace BinomialPowerSums.AffineDirectImage
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {A B : CommRingCat.{u}} (f : A ⟶ B) (M : ModuleCat.{u} B)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

private abbrev push := (Scheme.Modules.pushforward (Spec.map f)).obj (tilde (R := B) M)
private abbrev discard := ModuleCat.restrictScalars f.hom
private abbrev asSheaf := (modulesSpecToSheaf (R := A)).obj (push f M)

private def topIso :
    (asSheaf f M).obj.obj (op ⊤) ≅ (discard f).obj M :=
  ((sheafSections _ _).obj (op ⊤)).mapIso ((pushforwardCompModulesSpecToSheafIso f).app (tilde M)) ≪≫
    (discard f).mapIso (tilde.isoTop M).symm

/-- As an A-module sheaf, the affine direct image of the B-module sheaf of M
is the associated sheaf for the underlying A-module of M. -/
def presheafIso :
    (asSheaf f M).obj ≅ structurePresheafInModuleCat A ((discard f).obj M) := by
  haveI := isIso_fromTildeΓ_pushforward f (tilde M)
  let h := (asIso (push f M).fromTildeΓ).symm ≪≫ (tilde.functor A).mapIso (topIso f M)
  exact (sheafToPresheaf _ _).mapIso ((modulesSpecToSheaf (R := A)).mapIso h) ≪≫
    tilde.modulesSpecToSheafIso ((discard f).obj M)

/-- The ordinary topological direct image, followed by restriction of
scalars, has the expected localized stalk even at primes outside the image. -/
def stalkIso (x : PrimeSpectrum A) :
    TopCat.Presheaf.stalk (X := PrimeSpectrum.Top A) (((TopCat.Sheaf.pushforward (ModuleCat.{u} B) (Spec.map f).base).obj
      ((modulesSpecToSheaf (R := B)).obj (tilde M))).obj ⋙ discard f) x ≅
      ModuleCat.of A (LocalizedModule x.asIdeal.primeCompl ((discard f).obj M)) := by
  let j := (sheafToPresheaf _ _).mapIso ((pushforwardCompModulesSpecToSheafIso f).app (tilde M))
  exact (TopCat.Presheaf.stalkFunctor (X := PrimeSpectrum.Top A) (ModuleCat.{u} A) x).mapIso (j.symm ≪≫ presheafIso f M) ≪≫
    AffineModuleStalk.iso A ((discard f).obj M) x

end
end BinomialPowerSums.AffineDirectImage
