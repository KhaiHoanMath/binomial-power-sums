import BinomialPowerSums.CompanionJets

/-! # Derivations annihilate algebraic elements over a field of constants

This separability step lets the logarithmic derivative obstruction be
used after changing the ambient differential field.
-/

namespace BinomialPowerSums.QuarticJet

open Polynomial

/-- If a derivation kills the coefficient field in characteristic zero,
it also kills every element algebraic over that field. -/
theorem algebraic_deriv {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K]
    (D : Derivation ℤ L L) (h : ∀ k : K, D (algebraMap K L k) = 0)
    {x : L} (hx : IsAlgebraic K x) : D x = 0 := by
  have chain (p : K[X]) : D (aeval x p) = aeval x (derivative p) * D x := by
    induction p using Polynomial.induction_on with
    | C a => rw [aeval_C, h, derivative_C, map_zero, zero_mul]
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, add_mul]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_add,
        map_mul (aeval x) _ X, map_mul (aeval x) _ X, aeval_X,
        D.leibniz, smul_eq_mul, smul_eq_mul, ih]
      ring
  have hz := chain (minpoly K x)
  rw [minpoly.aeval, map_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left
    ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K x))

end BinomialPowerSums.QuarticJet
