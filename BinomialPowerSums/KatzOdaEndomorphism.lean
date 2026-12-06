import BinomialPowerSums.KatzOdaDerivedBoundary
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! # The endomorphism obtained from the global Katz–Oda boundary

Extending nonnegative complexes by zero and shifting the kernel of the
Katz–Oda sequence left by one recovers the original relative complex.
The two minus signs in the differential cancel. This identifies the
connecting arrow as an endomorphism and permits application of derived
global sections and homology in any degree. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open scoped ZeroObject
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard
private abbrev emb := ComplexShape.embeddingUpNat
local notation "K" => RatFunc ℚ
variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K)) [Smooth p]
private abbrev F := relativeOverBase (k := ℚ) (SchemeForms.regularAlgebras p)

/-- The Katz–Oda boundary as an actual endomorphism of the relative complex
in the derived category of sheaves of rational vector spaces. -/
def katzOdaEndomorphism :
    DerivedCategory.Q.obj ((F p).extend emb) ⟶ DerivedCategory.Q.obj ((F p).extend emb) :=
  katzOdaDerivedBoundary p ≫
    (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app ((degreeDelay (F p)).extend emb) ≫
    DerivedCategory.Q.map (shiftDelayIso (F p)).hom

private abbrev sh := (TopCat.of X).Sheaf (ModuleCat.{0} ℚ)
private abbrev sectionF := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of X)) _ ⋙
  (evaluation (Opens (TopCat.of X))ᵒᵖ (ModuleCat ℚ)).obj (Opposite.op ⊤)

private def boundedObj : DerivedCategory.Plus (sh (X := X)) :=
  (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj
    ⟨(F p).extend emb, ⟨0, inferInstance⟩⟩))

/-- The rational-linear operator in each degree of the actual derived global
sections of the relative de Rham complex. -/
def katzOdaOnHypercohomology (q : ℤ) :=
  (DerivedCategory.homologyFunctor (ModuleCat ℚ) q).map
    (((sectionF (X := X)).rightDerivedFunctorPlus.map
      (ObjectProperty.homMk (X := boundedObj p) (Y := boundedObj p)
        (((DerivedCategory.quotientCompQhIso _).app _).hom ≫ katzOdaEndomorphism p ≫
          ((DerivedCategory.quotientCompQhIso _).app _).inv))).hom)

end
end BinomialPowerSums.UniversalExterior
