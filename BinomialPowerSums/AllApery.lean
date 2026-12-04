import BinomialPowerSums.AperyConvolution
import BinomialPowerSums.EulerZetaRecurrence
import BinomialPowerSums.HarmonicBulk

/-!
# Ordinary Apéry limits in every degree

The binomial probability weights concentrate the normalized deformation on
its central window. Its logarithmic harmonic moments converge to the even
zeta values. The Euler–Bernoulli formula identifies the resulting Newton
recursion with the Taylor coefficients of the inverse sinc power.
-/

namespace BinomialPowerSums.AperyConstants

open Filter Finset Companions PowerSeries
open scoped Topology

/-- The rescaled inverse sinc power has the even zeta values as the
coefficients of its logarithmic derivative. -/
theorem targetCoeff_recurrence (r d : ℕ) :
    (d+1:ℝ)*targetCoeff r (d+1) =
      (r:ℝ)*∑ i ∈ range (d+1), targetCoeff r (d-i) * zetaWeight i := by
  simpa only [← coeff_cot_zeta] using targetCoeff_log_recurrence r d

/-- Central convergence of the Taylor coefficient of every degree in a
binomial deformation of every exponent. -/
theorem deformationCoeff_bulkLimit (r d : ℕ) :
    BulkLimit (fun n k => (deformationCoeff r k (n-k) d:ℝ)) (targetCoeff r d) :=
  deformationCoeff_bulk_of_logarithm zetaWeight coeff_cot_zeta signedHarmonicPower_bulkLimit r d

/-- For every positive exponent and every even deformation degree, the
ordinary companion-to-seed ratio tends to its explicit Apéry value. -/
theorem ordinary_apery_limit (s j : ℕ) :
    Tendsto (fun n : ℕ => (ordinaryCompanion (s+1) j n:ℝ) / (ordinary (s+1) n:ℝ))
      atTop (𝓝 ((phi (s+1) j:ℝ)*Real.pi^(2*j))) :=
  ordinary_apery_of_logarithm zetaWeight coeff_cot_zeta signedHarmonicPower_bulkLimit s j

/-- The limit of every rational combination of a finite number of ordinary
companions, including every rational representative agreeing on a tail. -/
theorem ordinary_combination_apery_limit (s q : ℕ) (c : Fin q → ℚ) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j, c j * ordinaryCompanion (s+1) j.val n) :
    Tendsto (fun n : ℕ => (u n:ℝ) / (ordinary (s+1) n:ℝ)) atTop
      (𝓝 (∑ j, (c j:ℝ) * ((phi (s+1) j.val:ℝ)*Real.pi^(2*j.val)))) := by
  have h := tendsto_finsetSum univ (fun j _ => (ordinary_apery_limit s j.val).const_mul (c j:ℝ))
  apply h.congr'
  filter_upwards [hu] with n hn
  rw [hn]
  push_cast
  simp only [Finset.sum_div,mul_div_assoc]

end BinomialPowerSums.AperyConstants
