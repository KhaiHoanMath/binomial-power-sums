import BinomialPowerSums.RationalDifferentialOrder
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring

/-! # Rational ratios of powers and first-order differential equations

If two distinct powers of an integral seed have rational ratio, then
after cancellation a positive power of its rational lift satisfies
`P f^k = Q`. Differentiating and clearing the denominators shows that
`(P' Q - P Q') f + k P Q f' = 0`. This gives a nontrivial homogeneous
equation even when one of the polynomials vanishes at the origin.
-/

namespace BinomialPowerSums.LucasRelations

open DifferentialBound Polynomial
open scoped PowerSeries RatFunc

private theorem first_order_of_polynomial (f : ℚ⟦X⟧) (A B : ℚ[X]) (hb : B ≠ 0)
    (h : (A : ℚ⟦X⟧) * f + (B : ℚ⟦X⟧) * PowerSeries.derivative ℚ f = 0) :
    HasRationalOrderAtMost 1 f := by
  let P : Fin (1+1) → ℚ[X] := ![A, B]
  let φ := algebraMap ℚ[X] (RatFunc ℚ)
  refine ⟨fun i ↦ φ (P i), ⟨1, (map_ne_zero_iff φ (RatFunc.algebraMap_injective ℚ)).mpr hb⟩, ?_⟩
  apply (rationalOperatorAnnihilates_iff_of_clear (μ := 1) (fun i ↦ φ (P i)) 1 P
    one_ne_zero (by intro i; rw [map_one, one_mul]) f).mpr
  rw [Fin.sum_univ_two]
  exact h

/-- The polynomial equation obtained by logarithmic differentiation of
a positive power, written without inverting any formal series. -/
private theorem positive_power (f : ℚ⟦X⟧) (k : ℕ) (hk : 0 < k)
    (P Q : ℚ[X]) (hp : P ≠ 0) (hq : Q ≠ 0)
    (he : (P : ℚ⟦X⟧) * f ^ k = (Q : ℚ⟦X⟧)) :
    HasRationalOrderAtMost 1 f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply first_order_of_polynomial f (P.derivative * Q - P * Q.derivative)
    (C (↑(n+1 : ℕ) : ℚ) * P * Q)
  · exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (by positivity)) hp) hq
  have hd := congrArg (PowerSeries.derivative ℚ) he
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_coe,
    PowerSeries.derivative_coe, PowerSeries.derivative_pow, Nat.succ_sub_one] at hd
  simp only [Polynomial.coe_sub, Polynomial.coe_mul]
  rw [Polynomial.coe_C, map_natCast]
  rw [← he, ← hd, pow_succ]
  ring

/-- A rational ratio of two different powers of a seed of constant term
one implies a first-order equation over the rational function field. -/
theorem power_ratio (f : ℤ⟦X⟧) (hf : PowerSeries.constantCoeff f = 1)
    (i j : ℕ) (hij : i ≠ j) (P Q : Polynomial ℤ) (hp : P ≠ 0) (hq : Q ≠ 0)
    (he : (P : ℤ⟦X⟧) * f ^ i = (Q : ℤ⟦X⟧) * f ^ j) :
    HasRationalOrderAtMost 1 (PowerSeries.map (Int.castRingHom ℚ) f) := by
  let φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  have hf' : f ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hf
    exact zero_ne_one hf
  have hne := (map_ne_zero_iff (PowerSeries.map φ)
    (PowerSeries.map_injective φ hφ)).mpr hf'
  have hpoly {U : ℤ[X]} (hu : U ≠ 0) : U.map φ ≠ 0 := by
    intro hz
    exact hu (Polynomial.map_injective φ hφ (hz.trans (Polynomial.map_zero φ).symm))
  have h := congrArg (PowerSeries.map φ) he
  rw [map_mul, map_mul, map_pow, map_pow, ← Polynomial.polynomial_map_coe,
    ← Polynomial.polynomial_map_coe] at h
  rcases lt_or_gt_of_ne hij with hij' | hij'
  · apply positive_power _ (j-i) (Nat.sub_pos_of_lt hij') _ _ (hpoly hq) (hpoly hp)
    apply mul_right_cancel₀ (pow_ne_zero i hne)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hij'.le]
    exact h.symm
  · apply positive_power _ (i-j) (Nat.sub_pos_of_lt hij') _ _ (hpoly hp) (hpoly hq)
    apply mul_right_cancel₀ (pow_ne_zero j hne)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hij'.le]
    exact h

end BinomialPowerSums.LucasRelations
