import BinomialPowerSums.AlternatingGrowthBounds
import PrimeNumberTheoremAnd.MediumPNT

/-! # The alternating denominator growth rate -/

namespace BinomialPowerSums

open Finset Filter Topology Companions

/-- The alternating exponential denominator rate in every positive grade. -/
theorem alternating_denominator_growth (s J N₀ : ℕ) (hJ : 0 < J) (hs : 2*J < s)
    (c : ℕ → ℚ) (hc : c J ≠ 0) :
    Tendsto (fun n : ℕ ↦ Real.log (commonDenominator
      (fun k ↦ ∑ j ∈ range (J+1), c j * alternatingCompanion (s+1) j k) N₀ n) / n)
      atTop (𝓝 (4*J-1 : ℝ)) :=
  alternating_growth_of_lcm_asymptotic (lcm_asymptotic_of_pnt MediumPNT) s J N₀ hJ hs c hc

end BinomialPowerSums
