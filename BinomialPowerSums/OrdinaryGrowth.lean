import BinomialPowerSums.PrimeAsymptotics
import PrimeNumberTheoremAnd.MediumPNT

/-! # The ordinary denominator growth rate -/

namespace BinomialPowerSums

open Filter Topology Finset Companions

theorem ordinary_denominator_growth (r J N₀ : ℕ) (hr : 0 < r)
    (c : ℕ → ℚ) (hc : c J ≠ 0) :
    Tendsto (fun n : ℕ ↦ Real.log (commonDenominator
      (fun m ↦ ∑ j ∈ range (J+1), c j * ordinaryCompanion r j m) N₀ n) / n)
      atTop (𝓝 (2*J : ℝ)) :=
  ordinary_growth_of_lcm_asymptotic (lcm_asymptotic_of_pnt MediumPNT) r J N₀ hr c hc

end BinomialPowerSums
