import BinomialPowerSums.JetOrbitExact

/-! # The homogeneous derivative field and the complementary companions -/

namespace BinomialPowerSums.CompanionJets

open scoped RatFunc LaurentSeries
noncomputable section

/-- The indices of the inhomogeneous canonical companions. -/
abbrev highRows (f : Label) := {j : Fin f.width // f.homogeneous ≤ j.val}

/-- All derivatives of the homogeneous canonical companions. -/
def lowField (f : Label) : IntermediateField (RatFunc ℂ) (LaurentSeries ℂ) :=
  IntermediateField.adjoin (RatFunc ℂ) {x : LaurentSeries ℂ |
    ∃ j : Fin f.width, j.val < f.homogeneous ∧ ∃ k : ℕ, jet (f.companion j) k = x}

end
end BinomialPowerSums.CompanionJets
