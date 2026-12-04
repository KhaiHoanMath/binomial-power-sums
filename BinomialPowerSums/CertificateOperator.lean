import BinomialPowerSums.Telescoping
import Mathlib.Algebra.Polynomial.Taylor

/-! # The rational summation-variable difference operator -/

namespace BinomialPowerSums.RationalCertificate
open Polynomial
noncomputable section

abbrev K := RatFunc ℚ
abbrev F := RatFunc K
abbrev row : K := RatFunc.X
abbrev emb := algebraMap K[X] F

private def translatePolynomial : K[X] →+* F :=
  emb.comp ((taylorEquiv (1:K)).toRingEquiv.toRingHom)

/-- Substitute `k+1` for the summation variable. -/
def translate : F →+* F :=
  RatFunc.liftRingHom translatePolynomial (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    ((RatFunc.algebraMap_injective K).comp (taylorEquiv (1:K)).injective))

@[simp] theorem translate_emb (P : K[X]) : translate (emb P) = emb (taylor 1 P) :=
  RatFunc.liftRingHom_algebraMap _ _ P

/-- The binomial Gosper difference with sign `ε` and exponent `r`. -/
def difference (ε : K) (r : ℕ) (b : F) : F :=
  RatFunc.C ε * (emb (C row-X)/emb (X+1))^r * translate b-b

end
end BinomialPowerSums.RationalCertificate
