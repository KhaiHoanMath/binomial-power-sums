import BinomialPowerSums.MiddleDescentTransport
import BinomialPowerSums.MiddleDescentAffineClass
import BinomialPowerSums.MiddleDescentForm

/-! # Lifting the class of an affine differential to the compactification

This uses only the existence of the indicated regular extension of a dx
and vanishing of the degree-two term of the de Rham complex on the model.
-/
namespace BinomialPowerSums.MiddleDescent.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ParameterCotangent UniversalExterior
open RelativePeriodAlgebra VectorSheafScalars PeriodSubquotient Opposite
open TopologicalSpace AffineRegular KaehlerDifferential EtaleCurveDeRham SchemeForms
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

variable (A : Type) [CommRing A] [Algebra K A] [Algebra (Polynomial K) A]
    [IsScalarTower K (Polynomial K) A] [Algebra.FormallyEtale (Polynomial K) A]
    {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (j : space A ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = base A)

theorem lift_of_regular
    (hz : IsZero ((sheafDeRhamComplex p).X 2))
    (a : A) (w : (omegaSheaf p).obj.obj (op ⊤))
    (h : (omegaSheaf p).obj.map (homOfLE (show j ''ᵁ ⊤ ≤ ⊤ from le_top)).op w =
      regularize p (j ''ᵁ ⊤) (pullOne (chartCoordinates p j hj) (a • D K A (x K A)))) :
    ∃ v, onH A p j hj v = affineClass A a := by
  let c := chartCoordinates p j hj
  rw [pullOne_smul,pullOne_D] at h
  obtain ⟨v,hv⟩ := exterior_representative p (j ''ᵁ ⊤) (c a) (c (x K A)) w h
  refine Classes.in_image j.base (sheafDeRhamComplex p) (C A) (resMap A p j hj)
    hz v (cycle A a) ?_
  erw [cycle_i]
  exact resMap_apply A p j hj v a (x K A) hv

end
end BinomialPowerSums.MiddleDescent.Etale
