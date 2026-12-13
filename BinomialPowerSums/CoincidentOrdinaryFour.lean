import BinomialPowerSums.CoincidentFourRecovery
import BinomialPowerSums.CoincidentParabolicIndependence

/-! # Four ordinary companions at their common first positive index

The first full-prime operation gives a quadratic flow on one normalized
companion difference and linear flows on two others. The two invariant
velocities are separated by their first nonintegral coefficients at `2p`
and `3p`. Their independence preserves the highest weighted part of every
relation along the flow. The original weight-two companion then supplies
the fourth independent element.
-/
namespace BinomialPowerSums.Coincident.HarmonicDigits
open PowerSeries PrimeJet FullPrimeBlocks CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 0

/-- Ordinary exponents three, four, five and six may all have companion
index one, over the field of every seed derivative in both families. -/
theorem ordinary_three_four_five_six :
    AlgebraicIndependent (field seeds)
      ![series (Companions.ordinaryCompanion 3 1),series (Companions.ordinaryCompanion 4 1),
        series (Companions.ordinaryCompanion 5 1),series (Companions.ordinaryCompanion 6 1)] :=
  four_of_coordinates parabolic_coordinates_independent

end
end BinomialPowerSums.Coincident.HarmonicDigits
