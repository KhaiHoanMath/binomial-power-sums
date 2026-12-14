import BinomialPowerSums.NilpotentLogFundamental
import BinomialPowerSums.NilpotentResidueMonodromy

/-!
# Residue bounds for the constructed regular-singular fundamental matrix

The constructive formal gauge transports an explicit residue nilpotence
bound to the same bound on formal logarithm variation. This passage is
uniform in the rank, the power-series coefficients, and the translation
parameter. Geometric bounds on a Gauss–Manin residue are separate inputs.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped PowerSeries
open NilpotentResidueGauge FormalMonodromy
noncomputable section

variable {K S n : Type*} [Field K] [CharZero K] [Field S] [CharZero S]
  [Fintype n] [DecidableEq n]

/-- An explicit residue nilpotence exponent is a monodromy exponent for
the actual formal fundamental matrix constructed by the gauge recurrence. -/
theorem logarithmicFundamental_variation_bound
    (f : K⟦X⟧ →+* S) (A : Matrix n n K⟦X⟧)
    (hA : IsNilpotent (A.map PowerSeries.constantCoeff)) (t : S)
    (σ : S →+* S) (hσ : ∀ a : K⟦X⟧, σ (f a) = f a)
    (c : S) (ht : σ t = t+c) (hc : σ c = c)
    (q : ℕ) (hq : (A.map PowerSeries.constantCoeff)^q = 0) :
    (variation σ.mapMatrix)^[q]
      (logarithmicFundamental f A hA t : Matrix n n S) = 0 := by
  unfold logarithmicFundamental
  simp only [Units.val_mul,mapUnit_val,gaugeUnit_val,nilpotentExpUnit_val]
  apply gauge_exponential_variation_bound σ _ _ q _ _ _ t c ht hc
  · have h := congrArg (f.comp PowerSeries.C).mapMatrix hq
    rw [map_pow,map_zero] at h
    simpa only [embeddedResidue,RingHom.mapMatrix_apply] using h
  · ext i j
    exact hσ (gauge A hA i j)
  · ext i j
    exact hσ (PowerSeries.C (PowerSeries.constantCoeff (A i j)))

/-- The same bound holds for each scalar entry of the full formal system. -/
theorem logarithmicFundamental_entry_variation_bound
    (f : K⟦X⟧ →+* S) (A : Matrix n n K⟦X⟧)
    (hA : IsNilpotent (A.map PowerSeries.constantCoeff)) (t : S)
    (σ : S →+* S) (hσ : ∀ a : K⟦X⟧, σ (f a) = f a)
    (c : S) (ht : σ t = t+c) (hc : σ c = c)
    (q : ℕ) (hq : (A.map PowerSeries.constantCoeff)^q = 0) (i j : n) :
    (variation σ)^[q] ((logarithmicFundamental f A hA t : Matrix n n S) i j) = 0 := by
  have h := congrArg (fun M : Matrix n n S => M i j)
    (logarithmicFundamental_variation_bound f A hA t σ hσ c ht hc q hq)
  simpa only [variation_iterate_entry,Matrix.zero_apply] using h

end
end BinomialPowerSums.DifferentialMatrix
