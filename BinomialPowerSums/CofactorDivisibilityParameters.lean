import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The local exponent in the cofactor degree bound

Here `q` is the row step, and `M = L - j` at the negative row `n = -j`.
The index of the first retained Jordan chain is `2 * M / q`.
-/

namespace BinomialPowerSums.Cofactor

open Finset

/-- The exponent `B_j` in Theorem A.3, before removing the common factor. -/
def baseline (r q M : ℕ) : ℕ :=
  r * (M / q) + ∑ i ∈ range ((r + 1 - 2 * M / q) / 2), (2 * r - 1 - 2 * (2 * M / q + 2 * i))

end BinomialPowerSums.Cofactor
