import BinomialPowerSums.ComparisonBoundOpen

/-!
# Moving rational punctures cannot carry the higher seed systems

The simple-pole representatives have no denominator growth, so the
arithmetic obstruction excludes every positive cohomological degree.
The independent degree-zero obstruction finishes the statement.
-/

namespace BinomialPowerSums.AffineComparison

open AffineRegular ParameterCotangent VectorSheafScalars FaceStratumCech
open CategoryTheory
open UniversalExterior KaehlerDifferential RelativePeriodAlgebra PeriodSubquotient
open scoped ExteriorAlgebra Classical
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace PartialFractions

variable {A : Type} [CommRing A] [Algebra K A] {I : Type}


open AlgebraicGeometry DifferentialBound DifferentialEquation HarmonicPeriods
open SeedSharp SeedPropagation
open scoped Differential
attribute [local instance] rationalParameter

variable {r μ j : ℕ} {u : ℕ → ℚ} {M : Fin (μ+1) → K}
  (hr : 3 ≤ r)
  (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
    Set (ℕ → ℚ)))
  (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} μ)
  (hM : RationalOperatorAnnihilates M (PowerSeries.mk u)) (hl : M (Fin.last μ) ≠ 0)

include hr hu hμ hM hl

theorem Line.excludes [Finite I] {a : I → K} {x : A} {y : I → A}
    [Smooth (structureMap A)] (h : Line a x y)
    (P : Derivation ℤ A A) (hP : ∀ c : K, P (algebraMap K A c) = algebraMap K A c′)
    (hg : GrowthLift P hP) :
    ¬ (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection (structureMap A) (j : ℤ)) := by
  intro hs
  have hj := MiddleDescent.positive_degree (r:=r) hr hu hμ hM hl
    (j:=j) ⟨_,structureMap A,inferInstance,inferInstance,inferInstance,hs⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact h.no_growth (show 0 < r-2 by omega)
    (seed_pole_growth P hP (k:=k) (r:=r) (by omega) hu hμ hM hl hg hs)

attribute [local instance] open_smooth

theorem open_excludes [Fintype I] (a : I → K) (ha : Function.Injective a) :
    ¬ (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection (structureMap (OpenRing a)) (j : ℤ)) := by
  obtain ⟨_,h⟩ := line_of_open a ha
  exact h.excludes hr hu hμ hM hl (parameterDerivative (denominator a))
    (parameter_algebraMap (denominator a))
    ((parameter_localization (denominator a)).growthLift _ _)

end PartialFractions

end
end BinomialPowerSums.AffineComparison
