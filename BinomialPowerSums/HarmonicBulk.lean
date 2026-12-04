import BinomialPowerSums.BulkLimit
import BinomialPowerSums.HarmonicBulkBounds

/-! # The two-sided zeta limits of the deformation's harmonic power sums -/

namespace BinomialPowerSums.Companions

/-- In the bulk of a Pascal row, the odd harmonic differences cancel and the
even harmonic powers converge to twice their zeta sum. -/
theorem signedHarmonicPower_bulkLimit (i : ℕ) :
    BulkLimit (fun n k => (harmonicPower (i+1) k : ℝ) +
      (-1:ℝ)^(i+1)*(harmonicPower (i+1) (n-k):ℝ))
      (if Even (i+1) then 2*∑' v : ℕ, 1/(v:ℝ)^(i+1) else 0) :=
  ⟨signedHarmonicPower_central i,signedHarmonicPower_growth i⟩

end BinomialPowerSums.Companions
