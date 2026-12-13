import BinomialPowerSums.MiddleDescentLift
import BinomialPowerSums.MiddleDescentAction
import BinomialPowerSums.MiddleDescentPeriod

/-! # Realization of a horizontal period by extension of a differential

Let a smooth curve over the parameter field have an étale-coordinate
open. If a dx extends to a regular differential, then the module of
the least annihilator of any horizontal period killing the kernel of the class map on
that open occurs in the first algebraic de Rham group of the curve.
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

open CentralBinomialGeometry DifferentialBound
attribute [local instance 2500] algBaseExpansion
variable [Smooth p]

theorem period_of_regular
    (hz : IsZero ((sheafDeRhamComplex p).X 2))
    (a : A) (w : (omegaSheaf p).obj.obj (op ⊤))
    (h : (omegaSheaf p).obj.map (homOfLE (show j ''ᵁ ⊤ ≤ ⊤ from le_top)).op w =
      regularize p (j ''ᵁ ⊤) (pullOne (chartCoordinates p j hj) (a • D K A (x K A))))
    (g : A →ₗ[K] Expansion)
    (hg : (functionConnection K A).Horizontal expansionConnection g)
    (hk : LinearMap.ker (affineClass A) ≤ LinearMap.ker g)
    {s : PowerSeries ℚ} (hs : g a = HahnSeries.ofPowerSeries ℤ ℚ s)
    {μ : ℕ} (hμ : IsLeast {n | HasRationalOrderAtMost n s} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M s)
    (hl : M (Fin.last μ) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection p 1) :=
  realization_of_lift (onH A p j hj) (onH_horizontal A p j hj)
    (affineClass A) (affineClass_horizontal A (exact_chart A p j hj)) g hg hk a
    (lift_of_regular A p j hj hz a w h) hs hμ hM hl

end
end BinomialPowerSums.MiddleDescent.Etale
