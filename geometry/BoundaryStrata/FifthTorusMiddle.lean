import BoundaryStrata.TorusAmbientCohomology
import BinomialPowerSums.FifthSimple

/-! # The actual fifth-power seed on its original threefold

The minimal fifth-power differential module is simple of rank four.
Consequently it cannot come from the scalar top cohomology of the ambient
four-dimensional torus. Its actual seed period and the horizontal first
residue put it in degree three on the literal ordinary polar hypersurface.
-/

namespace BinomialPowerSums.FifthTorusMiddle
open AlgebraicGeometry CategoryTheory ParameterCotangent RelativePeriodAlgebra
open PeriodSubquotient DifferentialBound TorusHypersurface FifthFrobenius HarmonicPeriods
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

private theorem actual_seed_constituent : Full.connection.IsSubquotientOf
    (formalDerivativeConnection FifthLocal.fifthSeries) := by
  let e := minimalOperatorEquiv fifth_minimal_with_long_block.1
    rationalOperator_annihilates rationalOperator_leading_ne_zero
  apply Connection.IsSubquotientOf.of_factor e.toLinearMap LinearMap.id
    (minimalOperatorEquiv_horizontal fifth_minimal_with_long_block.1
      rationalOperator_annihilates rationalOperator_leading_ne_zero) (fun _ => rfl)
  · rw [LinearMap.ker_eq_bot.mpr e.injective]
    exact bot_le
  · exact Function.surjective_id

/-- An unconditional degree-three realization of the actual rank-four
ordinary fifth-power module on its original smooth torus hypersurface. -/
theorem fifth_seed_hypersurface : Full.connection.IsSubquotientOf
    (gaussManinConnection
      ((polarDivisor 4 (ordinarySymbol 4)).subschemeι≫ambientMap 4) 3) := by
  apply TorusAmbientCohomology.ordinary_seed_hypersurface Full.connection fifth_simple
    (TorusAmbientCohomology.not_scalar_of_finrank Full.connection (by
      rw [Full.module_finrank]
      decide)) 3
  exact actual_seed_constituent

end
end BinomialPowerSums.FifthTorusMiddle
