import BinomialPowerSums.ComparisonDescentCompatibility

/-!
# Standard smooth descent for simple Gauss–Manin constituents

For every smooth separated finite type scheme over ℚ(z), a simple
subquotient of its degree-d cohomology already occurs on a standard
smooth affine scheme in degree at most d. Thus the only arithmetic
hypothesis in the last lower bound concerns standard smooth algebras.
-/

namespace BinomialPowerSums.AffineComparison
open CategoryTheory AlgebraicGeometry UniversalExterior ParameterCotangent
open RelativePeriodAlgebra PeriodSubquotient MiddleDescent TopologicalSpace
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
open DivisorialLog.RingComplex
variable {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j]
  (p : X ⟶ Spec (.of K))
private abbrev W := SchemeForms.regularAlgebras (j ≫ p)
open OpenHypercohomology

variable [Smooth p]

theorem corresponds (q : ℤ) :
    Nonempty (Corresponds (localScalar p) (localDerivative p) j.opensRange q
      (gaussManinConnection (j ≫ p) q)) := by
  rw [← Scheme.Hom.image_top_eq_opensRange]
  let A := relativeHyperIso (W j p) q
  have h := compareMap_iso j p q
  let B := asIso (compareMap j p q)
  refine ⟨⟨(A ≪≫ B).toLinearEquiv.toAddEquiv,?_,?_⟩⟩
  · intro r x
    have hs := ConcreteCategory.congr_hom (relativeHyperIso_scalar (W j p) q r) x
    have hc := ConcreteCategory.congr_hom (compare_scalar j p q r) (A.hom x)
    exact (congrArg B.hom hs).trans hc
  · intro x
    have he : A.hom ((gaussManinConnection (j ≫ p) q).deriv x) =
        katzOdaBoundary (j ≫ p) q (A.hom x) :=
      ConcreteCategory.congr_hom A.inv_hom_id _
    exact (congrArg B.hom he).trans
      (ConcreteCategory.congr_hom (compare_derivative j p q) (A.hom x))

theorem common_operations : CommonOperations p :=
  ⟨localComplex p,localScalar p,localDerivative p,fun _ j _ q => corresponds j p q⟩

theorem horizontal_below (q : ℕ) : HorizontalBelow q :=
  fun d _ _ p _ _ _ => (common_operations p).segment d

theorem standard_descent {V : Type} [AddCommGroup V] [Module K V] {G : Connection K V}
    {d : ℕ} (hG : G.Simple) (h : SmoothDegree d G) :
    ∃ k ≤ d, ChartOccurrence G k :=
  chart_of_horizontal (horizontal_below (d+1)) (by omega) hG h

open DifferentialBound DifferentialEquation HarmonicPeriods SeedSharp SeedPropagation
attribute [local instance 2000] Ring.toIntAlgebra
variable {r μ : ℕ} {u : ℕ → ℚ} {M : Fin (μ+1) → K}
  (hr : 2 ≤ r)
  (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
    Set (ℕ → ℚ)))
  (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} μ)
  (hM : RationalOperatorAnnihilates M (PowerSeries.mk u)) (hl : M (Fin.last μ) ≠ 0)

include hr hu hμ hM hl

theorem lower_of_standard {d : ℕ} (hb : StandardBoundBelow (r-2))
    (h : SmoothDegree d (scalarOperatorConnection (differentialCoefficients M))) : r-2 ≤ d :=
  lower_of_horizontal hr hu hμ hM hl (horizontal_below _) hb h

theorem sharp_of_standard (hp : ProjectiveDegreeAtMost (r-2)
    (scalarOperatorConnection (differentialCoefficients M))) (hb : StandardBoundBelow (r-2)) :
    ProjectiveDegree (r-2) (scalarOperatorConnection (differentialCoefficients M)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))} (r-2) :=
  sharp_of_horizontal hr hu hμ hM hl hp (horizontal_below _) hb

end
end BinomialPowerSums.AffineComparison
