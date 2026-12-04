import BinomialPowerSums.Companions

/-! # Local power series for Lucas digit blocks -/

namespace BinomialPowerSums.OrdinaryDigitExpansion

open Finset PowerSeries Companions

noncomputable section

/-- The deformation factor for the column `pj+t` in row `pa+b`, after
removing the two ordinary binomial factors. Its series variable is `p`. -/
def digitSeries (a j : ℚ) (r b t : ℕ) : PowerSeries ℚ :=
  ((∏ h ∈ range b, (1+C (a*reciprocalWeight h)*X)) *
    side (fun h => -j*reciprocalWeight h) t *
    side (fun h => -(a-j)*reciprocalWeight h) (b-t))^r

/-- The full low-digit residual of a proposed ordinary recurrence at a fixed base row. -/
def digitResidual {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b : ℕ) (a j : ℚ) : PowerSeries ℚ :=
  ∑ i, (((P i).comp (Polynomial.C (b : ℚ)+Polynomial.C a*Polynomial.X) : Polynomial ℚ) : PowerSeries ℚ) *
    ∑ t ∈ range (b+i.val+1), C (((b+i.val).choose t : ℚ)^r) * digitSeries a j r (b+i.val) t

end

end BinomialPowerSums.OrdinaryDigitExpansion
