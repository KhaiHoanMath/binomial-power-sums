import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Rat.Defs

/-! # The homogeneous form of one signed digit residual -/

namespace BinomialPowerSums.SignedMobius

open Polynomial Finset

noncomputable def form (d : ℕ) (c : ℕ → ℚ) (a x : ℚ[X]) : ℚ[X] :=
  ∑ h ∈ range (d/2+1), C (c (2*h)) * a^(d-2*h) * x^(2*h)

end BinomialPowerSums.SignedMobius
