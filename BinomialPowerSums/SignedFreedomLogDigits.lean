import BinomialPowerSums.SignedFreedomDigits

/-!
# The signed logarithmic series

The label `s` indexes exponent `s+1`. The alternating seed and
the harmonic correction use the same rescaling of the even rows.
-/

namespace BinomialPowerSums.SignedFreedom.Digits

open PowerSeries Coincident.SignedHarmonicDigits HalfBlocks
open scoped PowerSeries
noncomputable section

def logSeries (s : ℕ) : ℚ⟦X⟧ := mk (fun n ↦ (-1:ℚ)^n * evenH (s+1) (2*n))
def logNormalized (s : ℕ) : ℚ⟦X⟧ := logSeries s * halfInverse s

theorem log_seed_normalized (s : ℕ) : F s * logNormalized s = logSeries s := by
  rw [logNormalized,mul_left_comm,half_seed_inverse,mul_one]

@[simp] theorem log_normalized_zero (s : ℕ) : constantCoeff (logNormalized s) = 0 := by
  simp [logNormalized,logSeries,evenH,harmonic]

theorem log_normalized_one (s : ℕ) :
    coeff 1 (logNormalized s) = (s+1:ℚ) * ((2:ℚ)^(s+1)-3)/2 := by
  rw [logNormalized,coeff_one_mul,half_inverse_zero]
  simp [logSeries,evenH,harmonic,Finset.sum_range_succ,Companions.reciprocalWeight,Nat.choose]
  ring

end
end BinomialPowerSums.SignedFreedom.Digits
