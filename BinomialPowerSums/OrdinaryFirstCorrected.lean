import BinomialPowerSums.OrdinaryWeightedFirst

/-! # A quadratic correction of the first ordinary companion

Subtracting a multiple of the square of the harmonic reference turns
the first companion's parabolic prime flow into an affine flow. This
permits the reference itself to be retained for later companion indices.
-/

namespace BinomialPowerSums.Coincident.OrdinaryVariable
open PowerSeries PrimeJet SharedPrime HarmonicDigits HigherIndex
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

def firstCorrected (r : ℕ) : ℚ⟦X⟧ :=
  HigherIndex.coordinate 1 (r-1)-C (((r:ℚ)-3)/2)*HarmonicDigits.a^2

/-- The corrected actual first row has the invariant affine harmonic
series as its exact weight-one velocity. -/
theorem firstCorrected_first (r : ℕ) (hr : 5 ≤ r) :
    WeightedPrimeBlocks.First 1 (firstCorrected r) (affineHarmonic r) := by
  have hy : WeightedPrimeBlocks.First 1 (HigherIndex.coordinate 1 (r-1))
      (normalized r-normalized 3) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
      coordinate_first 1 (r-1) (by decide) (by omega)
  have ha : WeightedPrimeBlocks.First 1 HarmonicDigits.a 1 :=
    WeightedPrimeBlocks.First.of_full a_first
  have hc : (2:ℚ⟦X⟧)*C (((r:ℚ)-3)/2)=C ((r:ℚ)-3) := by
    rw [show (2:ℚ⟦X⟧)=C (2:ℚ) by rw [map_ofNat],← map_mul]
    congr 1
    ring
  have h := hy.sub ((WeightedPrimeBlocks.First.rational_constant
    (by decide : 0 < 1) (((r:ℚ)-3)/2)).mul (ha.mul ha))
  convert h using 1
  · simp only [firstCorrected,pow_two]
  · simp only [zero_mul,zero_add,one_mul,mul_one]
    calc
      affineHarmonic r = normalized r-normalized 3-C ((r:ℚ)-3)*HarmonicDigits.a := by
        simp only [affineHarmonic,HarmonicDigits.a,map_sub,map_natCast,map_ofNat]
        ring
      _ = _ := by rw [← hc]; ring

end
end BinomialPowerSums.Coincident.OrdinaryVariable
