import BinomialPowerSums.DigitFactors

/-! # Local power series for signed Lucas digit blocks -/

namespace BinomialPowerSums.AlternatingDigitExpansion

open Finset PowerSeries Companions OrdinaryDigitExpansion

noncomputable section

/-- Signed low-digit residual. The parameter `a` is the high digit in the
even binomial row, so the high part of the recurrence argument is `a/2`. -/
def digitResidual {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b : ℕ) (a j : ℚ) : PowerSeries ℚ :=
  ∑ i, (((P i).comp (Polynomial.C (b : ℚ)+Polynomial.C (a/2)*Polynomial.X) : Polynomial ℚ) : PowerSeries ℚ) *
    ∑ t ∈ range (2*(b+i.val)+1), C ((-1 : ℚ)^(b+i.val+t) * ((2*(b+i.val)).choose t : ℚ)^r) *
      digitSeries a j r (2*(b+i.val)) t

end
end BinomialPowerSums.AlternatingDigitExpansion
