import BinomialPowerSums.TaylorTracking

/-! # New denominator primes in a homogeneous differential equation -/

namespace BinomialPowerSums.DifferentialBound

open Filter Finset ArithmeticTransfer Polynomial

/-- A triangular coefficient recurrence valid from the constant term. -/
def EulerEquation {m : ℕ} (P : Fin (m+1) → ℚ[X]) (u : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, ∑ i, (if i.val≤n then (P i).eval (n:ℚ)*u (n-i.val) else 0) = 0

/-- At the indicated index the denominator gains w powers of p relative to
the bound p^t on every preceding coefficient. -/
def PrimeWindow (u : ℕ → ℚ) (I : ℕ → ℕ) (w t : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → padicNorm p (u (I p)) = (p:ℚ)^(w+t) ∧
    ∀ n<I p, padicNorm p (u n) ≤ (p:ℚ)^t

end BinomialPowerSums.DifferentialBound
