import BinomialPowerSums.ClosedStratumProducts
import BinomialPowerSums.ClosedStratumDirectImage
import BinomialPowerSums.VectorSheafCohomology
import BinomialPowerSums.HypercohomologyDelay
import BinomialPowerSums.DivisorialGraded

/-! # Hypercohomology of the residue complex

The weight w piece has one summand for every intersection of w
components. Its cohomology in degree q is the finite product of their
de Rham cohomology groups in degree q-w. This is proved for the
shifted residue target, then transported along a residue isomorphism.
-/

namespace BinomialPowerSums
noncomputable section
open CategoryTheory AlgebraicGeometry UniversalExterior
open DivisorialLog HypercohomologyExact
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u}
variable (p : X ⟶ Spec (.of K))
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

namespace ClosedForms

/-- Cohomology of a finite family of direct images, expressed on the closed schemes. -/
def familyHypercohomologyIso [Finite ι] (I : ι → X.IdealSheafData) (q : ℤ) :
    hypercohomology (familyComplex p I) q ≅
      ModuleCat.of K (∀ i : ι, hypercohomology (sheafDeRhamComplex ((I i).subschemeι ≫ p)) q) :=
  VectorSheafFamily.hypercohomologyPiIso (fun i => ClosedForms.directComplex p (I i)) q ≪≫
    (LinearEquiv.piCongrRight (fun i => (ClosedForms.directHypercohomologyIso p (I i) q).toLinearEquiv)).toModuleIso

end ClosedForms

namespace DivisorialLog
variable (D : ι → X.IdealSheafData)

/-- The family of ordinary de Rham groups on the actual scheme-theoretic
intersections. There is no quotient by permutations in this definition. -/
abbrev strataGroups (w : ℕ) (r : ℤ) :=
  ModuleCat.of K (∀ T : Labels ι w, hypercohomology
    (sheafDeRhamComplex ((stratumIdeal D T.1).subschemeι ≫ p)) r)

/-- Cohomology of the delayed target, with its degree correction. -/
def delayedStrataHyperIso [Finite ι] (w : ℕ) (q : ℤ) :
    hypercohomology (iteratedDelay (strataComplex p D w) w) q ≅ strataGroups p D w (q-w) := by
  letI := Fintype.ofFinite ι
  exact delayGroupIso (DerivedOpenDirectImage.sections K X) (strataComplex p D w)
    w q (q-w) (by omega) ≪≫
    ClosedForms.familyHypercohomologyIso p (fun T : Labels ι w => stratumIdeal D T.1) (q-w)

/-- A residue isomorphism of complexes identifies graded cohomology with
the product of the ordinary de Rham groups on intersections. -/
def gradeHyperIsoOfResidue [Finite ι] (U : X.Opens) (w : ℕ)
    (e : gradedSheafComplex p U w ≅ iteratedDelay (strataComplex p D (w+1)) (w+1)) (q : ℤ) :
    hypercohomology (gradedSheafComplex p U w) q ≅ strataGroups p D (w+1) (q-(w+1:ℕ)) :=
  (derivedGroup (DerivedOpenDirectImage.sections K X) q).mapIso e ≪≫
    delayedStrataHyperIso p D (w+1) q

end DivisorialLog
end
end BinomialPowerSums
