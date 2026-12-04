import BinomialPowerSums.Telescoping
import Mathlib.Analysis.Complex.Basic

/-! # Centered certificates after homogeneous rescaling of the row -/

namespace BinomialPowerSums.LeadingCertificate

open Polynomial Finset
noncomputable section

/-- In a downward row shift, put the centered summation coordinate equal to
`z A`, where `A` is half the row index (the polynomial variable). -/
def scaledFalling (z : ℂ) (r j : ℕ) : ℂ[X] :=
  (∏ l ∈ range j, (C (1-z)*X - C (l:ℂ)))^r

/-- Homogeneous rescaling of the symbol of a finite difference certificate. -/
def scaledSymbol (z : ℂ) (r j : ℕ) : ℂ[X] :=
  (C (z+1)*X)^r * (C z*X-C (1/2:ℂ))^j

/-- Contribution to degree `D` of the scalar coefficient of a factor of
formal weight `e`, with zero contribution below `e`. -/
def topCoeff (P : ℂ[X]) (e D : ℕ) : ℂ :=
  if e≤D then P.coeff (D-e) else 0

end
end BinomialPowerSums.LeadingCertificate
