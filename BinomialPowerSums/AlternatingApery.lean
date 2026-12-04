import BinomialPowerSums.AlternatingAperyExtraction
import BinomialPowerSums.FourierJetOrder
import BinomialPowerSums.FourierPeriodization

/-! # The alternating Apéry ratio in all admissible degrees

Odd-frequency Poisson summation computes the Taylor coefficients of the
finite signed row through degree strictly less than the exponent. The first
odd mode dominates, giving the coefficient of cosine times inverse sinc.
-/

namespace BinomialPowerSums.AperyConstants

open Filter Finset Companions FourierJets FourierTaylor
open scoped Topology

/-- The manuscript's alternating Apéry limit. This includes the vanishing
boundary coefficient when the exponent is odd. -/
theorem alternating_apery_limit (r j : ℕ) (hr : 2 ≤ r) (hj : 2*j < r) :
    Tendsto (fun n : ℕ => (alternatingCompanion r j n:ℝ)/(alternating r n:ℝ)) atTop
      (𝓝 ((beta r j:ℝ)*Real.pi^(2*j))) := by
  apply alternating_apery_limit_of_modes hr
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  intro d hd
  exact fourier_coeff_eq_of_isBigO (analytic_finiteKernelRow r n) (analytic_sliceModes r n)
    (FourierPeriodization.finiteKernelRow_sub_sliceModes r n hr hn) (hd.trans_lt hj)

/-- Actual ratio limits for arbitrary rational representatives of the
alternating companion space. -/
theorem alternating_combination_apery_limit (r q : ℕ) (hr : 2 ≤ r) (hq : ∀ j : Fin q, 2*j.val < r)
    (c : Fin q → ℚ) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j, c j * alternatingCompanion r j.val n) :
    Tendsto (fun n : ℕ => (u n:ℝ) / (alternating r n:ℝ)) atTop
      (𝓝 (∑ j, (c j:ℝ)*((beta r j.val:ℝ)*Real.pi^(2*j.val)))) := by
  have h := tendsto_finsetSum univ (fun j _ => (alternating_apery_limit r j.val hr (hq j)).const_mul (c j:ℝ))
  apply h.congr'
  filter_upwards [hu] with n hn
  rw [hn]
  push_cast
  simp only [Finset.sum_div,mul_div_assoc]

end BinomialPowerSums.AperyConstants
