import BinomialPowerSums.ClosedStratumCohomology
import BinomialPowerSums.DivisorialResidueGluing

/-! # Poincaré residue on the graded cohomology groups

In each positive weight and each integer degree the residue map
identifies graded hypercohomology with one ordinary de Rham group
for each global set of component labels of that cardinality.
-/

namespace BinomialPowerSums
open CategoryTheory AlgebraicGeometry UniversalExterior DivisorialLog
open VectorSheafScalars VectorSheafImage
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u}
  (p : X ⟶ Spec (.of K))
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

namespace ClosedForms
variable (I : ι → X.IdealSheafData) (q : ℤ)

/-- Projection to one closed stratum followed by direct image comparison. -/
abbrev familyFactor (i : ι) :
    hypercohomology (familyComplex p I) q ⟶
      hypercohomology (sheafDeRhamComplex ((I i).subschemeι ≫ p)) q :=
  (hyperFunctor K (TopCat.of X) q).map (familyProjection p I i) ≫
    (hyperComparison K (I i).subschemeι.base q).app (sheafDeRhamComplex ((I i).subschemeι ≫ p))

/-- The product identification is the one induced by the individual projections. -/
theorem familyHypercohomologyIso_apply [Finite ι]
    (x : hypercohomology (familyComplex p I) q) (i : ι) :
    (familyHypercohomologyIso p I q).hom x i = familyFactor p I q i x := by
  have h := ConcreteCategory.congr_hom (VectorSheafFamily.hypercohomologyPiIso_proj
    (fun i => ClosedForms.directComplex p (I i)) q i) x
  exact congrArg (fun t => (hyperComparison K (I i).subschemeι.base q).app
    (sheafDeRhamComplex ((I i).subschemeι ≫ p)) t) h

end ClosedForms

namespace DivisorialLog
variable [Finite ι] [LinearOrder ι] (U : X.Opens) (D : ι → X.IdealSheafData)
  (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (ComponentChart p U V D)) (w : ℕ) (q : ℤ)

/-- Poincaré residue in cohomological degree q and positive weight w+1. -/
def globalResidueHyperIso :
    hypercohomology (gradedSheafComplex p U w) q ≅ strataGroups p D (w+1) (q-(w+1:ℕ)) :=
  gradeHyperIsoOfResidue p D U w (globalResidueIso p U D h w) q

end DivisorialLog
end
end BinomialPowerSums
