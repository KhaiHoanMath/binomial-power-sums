import BinomialPowerSums.Companions

/-! # The degree-one odd-row deformation -/

namespace BinomialPowerSums.Companions

noncomputable section

/-- The alternating deformation in odd rows, with the sign indexed by the
half-row. The first derivative at the origin is a rational harmonic sum. -/
def oddCompanion (r b : ℕ) : ℚ :=
  (-1:ℚ)^b * PowerSeries.coeff 1 (row (-1) r (2*b+1) reciprocalWeight)

end

end BinomialPowerSums.Companions
