import BinomialPowerSums.MiddleDescentChart
import BinomialPowerSums.MiddleDescentDixonForm
import BinomialPowerSums.MiddleDescentPlane

/-! # A minimal smooth projective realization for the alternating cubic

Proposition 11.3 for the alternating seed in exponent three, over ℚ(z).
The rank-two scalar module is a horizontal subquotient of degree-one
algebraic de Rham hypercohomology of the smooth projective Dixon cubic,
with its Katz–Oda connection. Negative degrees vanish and the degree-zero
obstruction applies to all smooth quasi-compact schemes over this field.
-/
namespace BinomialPowerSums.DixonElliptic.Affine
open CategoryTheory AlgebraicGeometry ProjectiveModel
open RelativePeriodAlgebra PeriodSubquotient DifferentialBound ParameterCotangent
noncomputable section
attribute [local instance] rationalParameter HasDerivedCategory.standard dixon_smooth
attribute [local instance 2500] CentralBinomialGeometry.algBaseExpansion
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
local notation "T" => (RatFunc.X : K)
local notation "F" => (PowerSeries.mk fun n => (alternating 3 n : ℚ))

/-- A direct realization in the proper curve's de Rham group for any
least operator of the alternating cubic series. -/
theorem least_in_proper_H1 {M : Fin (2+1) → K}
    (hm : RationalOperatorAnnihilates M F) (hl : M (Fin.last 2) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection (toBase T) 1) :=
  MiddleDescent.Etale.period_of_regular A (toBase T) chartInSmoothProper etaleChart_over
    (higherSheaf_isZero T generic_discriminant 2 le_rfl)
    inverseY (properInvariantForm T RatFunc.X_ne_zero generic_discriminant)
    properInvariantForm_etale coefficientPeriod coefficientPeriod_horizontal
    coefficientPeriod_factors coefficientPeriod_inverseY least_rational_order_two hm hl

theorem least_projective_minimal {M : Fin (2+1) → K}
    (hm : RationalOperatorAnnihilates M F) (hl : M (Fin.last 2) ≠ 0) :
    let D := scalarOperatorConnection (differentialCoefficients M)
    ProjectiveDegree (3-2) D ∧ IsLeast {j | SmoothDegree j D} (3-2) := by
  have hp := dixon_projective.subquotient (least_in_proper_H1 hm hl)
  refine ⟨hp,hp.smooth,fun _ h => ?_⟩
  exact MiddleDescent.positive_degree (r := 3) (u := fun n => (alternating 3 n : ℚ)) le_rfl (by simp)
    least_rational_order_two hm hl h

/-- Existence, order, rank, actual realization and sharp minimal degree. -/
theorem alternating_three_projective_minimal :
    IsLeast {d | HasRationalOrderAtMost d F} 2 ∧
    ∃ M : Fin (2+1) → K, M (Fin.last 2) = 1 ∧ RationalOperatorAnnihilates M F ∧
      Module.finrank K ((ℕ →₀ K) ⧸ (differentialRightProduct (differentialCoefficients M)).range) = 2 ∧
      let D := scalarOperatorConnection (differentialCoefficients M)
      D.IsSubquotientOf (gaussManinConnection (toBase T) 1) ∧
      ProjectiveDegree (3-2) D ∧ IsLeast {j | SmoothDegree j D} (3-2) := by
  obtain ⟨M,⟨hl,hm⟩,_⟩ := existsUnique_monic_of_least least_rational_order_two
  have hn : M (Fin.last 2) ≠ 0 := by rw [hl]; exact one_ne_zero
  exact ⟨least_rational_order_two, M, hl, hm,
    finrank_minimalOperatorQuotient least_rational_order_two hm hn,
    least_in_proper_H1 hm hn, least_projective_minimal hm hn⟩

end
end BinomialPowerSums.DixonElliptic.Affine
