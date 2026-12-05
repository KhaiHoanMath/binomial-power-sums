import BinomialPowerSums.FirstDifferenceRoot
import BinomialPowerSums.RationalDifferentialOrder

/-! # Transfer of a fixed differential equation to the original binomial sum -/

namespace BinomialPowerSums.DifferentialBound

open Companions Filter Finset

/-- Every nonzero rational differential operator annihilating the ordinary
companion combination annihilates the original binomial power sum. -/
theorem RationalOperatorAnnihilates.ordinary_seed {μ s J : ℕ} {R : Fin (μ+1) → RatFunc ℚ}
    {c u : ℕ → ℚ} (hu : RationalOperatorAnnihilates R (PowerSeries.mk u))
    (hn : ∃ i, R i ≠ 0) (hJ : 0 < J) (hc : c J ≠ 0)
    (he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * ordinaryCompanion (s+1) j n) :
    RationalOperatorAnnihilates R (PowerSeries.mk (fun n ↦ (ordinary (s+1) n : ℚ))) := by
  obtain ⟨m,P,_,_,eqn⟩ := eulerEquation_of_rational_operator R hn
  exact (eqn _).mpr (((eqn u).mp hu).ordinary_seed hJ hc he)

/-- Every nonzero rational differential operator annihilating the alternating
companion combination also annihilates the normalized alternating sum. -/
theorem RationalOperatorAnnihilates.alternating_seed {μ s J : ℕ} {R : Fin (μ+1) → RatFunc ℚ}
    {c u : ℕ → ℚ} (hu : RationalOperatorAnnihilates R (PowerSeries.mk u))
    (hn : ∃ i, R i ≠ 0) (hJ : 0 < J) (hs : 2*J < s) (hc : c J ≠ 0)
    (he : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * alternatingCompanion (s+1) j n) :
    RationalOperatorAnnihilates R (PowerSeries.mk (fun n ↦ (alternating (s+1) n : ℚ))) := by
  obtain ⟨m,P,_,_,eqn⟩ := eulerEquation_of_rational_operator R hn
  exact (eqn _).mpr (((eqn u).mp hu).alternating_seed hJ hs hc he)

end BinomialPowerSums.DifferentialBound
