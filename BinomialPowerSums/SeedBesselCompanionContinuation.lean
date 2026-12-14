import BinomialPowerSums.SeedBesselProductContinuation
import BinomialPowerSums.Companions

/-!
# Actual companions as restored primitive Bessel products

The formal logarithmic products constructed from the all-exponent
Bessel equation recover the repository's existing companion sequences.
This is an exact coefficient identity, including both the ordinary
family and the signed even pullback. No differential Galois or
convergence assertion is used.
-/

namespace BinomialPowerSums.SeedBesselCompanionContinuation

open Polynomial Finset Companions SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselParameterContinuation SeedBesselProductContinuation
open scoped PowerSeries
noncomputable section

/-- The reciprocal-weight side with negative deformation parameter. -/
def negativeSide (n : ℕ) : PowerSeries ℚ :=
  side (fun i => -reciprocalWeight i) n

private theorem negativeSide_succ (n : ℕ) :
    negativeSide (n + 1) = negativeSide n * geometric (-reciprocalWeight n) := by
  simp only [negativeSide, side, Finset.prod_range_succ]

private theorem linear_geometric_cancel (c : ℚ) (hc : c ≠ 0) :
    (PowerSeries.X + PowerSeries.C c) * geometric (-c⁻¹) = PowerSeries.C c := by
  have hcc : PowerSeries.C c * PowerSeries.C c⁻¹ = (1 : PowerSeries ℚ) := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have he : PowerSeries.X + PowerSeries.C c =
      PowerSeries.C c * (1 - PowerSeries.C (-c⁻¹) * PowerSeries.X) := by
    rw [map_neg]
    calc
      _ = PowerSeries.C c +
          (PowerSeries.C c * PowerSeries.C c⁻¹) * PowerSeries.X := by rw [hcc]; ring
      _ = _ := by ring
  rw [he, mul_assoc, mul_comm _ (geometric _), geometric_mul_one_sub, mul_one]

/-- The finite inverse products used by the actual companion definition
invert the shifted factorial polynomial, up to the scalar factorial. -/
theorem factorialPolynomial_mul_negativeSide (n : ℕ) :
    ((factorialPolynomial (K := ℚ) n : ℚ[X]) : PowerSeries ℚ) * negativeSide n =
      PowerSeries.C (n.factorial : ℚ) := by
  induction n with
  | zero => simp [factorialPolynomial, falling, negativeSide, side]
  | succ n ih =>
    rw [factorialPolynomial_split n 1, negativeSide_succ]
    simp only [falling, descPochhammer_one, X_comp,
      Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
    calc
      _ = (((factorialPolynomial (K := ℚ) n : ℚ[X]) : PowerSeries ℚ) * negativeSide n) *
          ((PowerSeries.X + PowerSeries.C ((n + 1 : ℕ) : ℚ)) *
            geometric (-reciprocalWeight n)) := by ring
      _ = PowerSeries.C (n.factorial : ℚ) * PowerSeries.C ((n + 1 : ℕ) : ℚ) := by
        rw [ih]
        congr 1
        exact linear_geometric_cancel _ (by positivity)
      _ = _ := by rw [← map_mul, Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-- The precise Pochhammer inverse in terms of the existing reciprocal
weight products. -/
theorem inverse_denominator (r n : ℕ) :
    (denominator (K := ℚ) r n)⁻¹ =
      PowerSeries.C ((n.factorial : ℚ)⁻¹)^r * negativeSide n ^ r := by
  symm
  apply (PowerSeries.eq_inv_iff_mul_eq_one (denominator_constant_ne_zero r n)).mpr
  rw [denominator]
  calc
    _ = PowerSeries.C ((n.factorial : ℚ)⁻¹)^r *
      (((factorialPolynomial (K := ℚ) n : ℚ[X]) : PowerSeries ℚ) * negativeSide n)^r := by
      rw [mul_pow]
      ring
    _ = PowerSeries.C ((n.factorial : ℚ)⁻¹)^r * PowerSeries.C (n.factorial : ℚ)^r := by
      rw [factorialPolynomial_mul_negativeSide]
    _ = 1 := by
      rw [← mul_pow, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_pow]

private theorem rescale_negativeSide (n : ℕ) :
    PowerSeries.rescale (-1 : ℚ) (negativeSide n) = side reciprocalWeight n := by
  simp [negativeSide, side, rescale_geometric]

private theorem reflected_inverse_denominator (r n : ℕ) :
    PowerSeries.rescale (-1 : ℚ) ((denominator (K := ℚ) r n)⁻¹) =
      PowerSeries.C ((n.factorial : ℚ)⁻¹)^r * side reciprocalWeight n ^ r := by
  have hc : PowerSeries.rescale (-1 : ℚ) (PowerSeries.C ((n.factorial : ℚ)⁻¹)) =
      PowerSeries.C ((n.factorial : ℚ)⁻¹) := by
    ext j
    by_cases hj : j = 0 <;>
      simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C, hj]
  rw [inverse_denominator, map_mul, map_pow, map_pow,
    hc, rescale_negativeSide]

/-- The complete parameter row arising from a restored primitive
product before extracting its degree. -/
def restoredPrimitiveRow (r : ℕ) (e : ℤ) (n : ℕ) : PowerSeries ℚ :=
  ∑ ik ∈ Finset.antidiagonal n,
    PowerSeries.C ((n.factorial : ℚ)^r * (e : ℚ)^ik.2) *
      (PowerSeries.rescale (-1 : ℚ) ((denominator r ik.1)⁻¹) *
        (denominator r ik.2)⁻¹)

theorem coeff_restoredPrimitiveRow (r : ℕ) (e : ℤ) (j n : ℕ) :
    PowerSeries.coeff j (restoredPrimitiveRow r e n) =
      (n.factorial : ℚ)^r * primitiveCoefficient r (e : ℚ) j n := by
  simp only [restoredPrimitiveRow, map_sum, PowerSeries.coeff_C_mul,
    primitiveCoefficient, Finset.mul_sum, mul_assoc]

private theorem factorial_ratio (r n i k : ℕ) (h : i + k = n) :
    (n.factorial : ℚ)^r * (i.factorial : ℚ)⁻¹ ^ r * (k.factorial : ℚ)⁻¹ ^ r =
      (n.choose k : ℚ)^r := by
  rw [Nat.cast_choose ℚ (by omega : k ≤ n), show n - k = i by omega,
    div_pow, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The restored primitive parameter row is exactly the reflected
formal binomial deformation already used to define the companions. -/
theorem restoredPrimitiveRow_eq_row (r : ℕ) (e : ℤ) (n : ℕ) :
    restoredPrimitiveRow r e n =
      PowerSeries.rescale (-1 : ℚ) (row e r n reciprocalWeight) := by
  have he (ik : ℕ × ℕ) (hik : ik ∈ Finset.antidiagonal n) :
      PowerSeries.C ((n.factorial : ℚ)^r * (e : ℚ)^ik.2) *
        (PowerSeries.rescale (-1 : ℚ) ((denominator r ik.1)⁻¹) *
          (denominator r ik.2)⁻¹) =
      PowerSeries.C ((e : ℚ)^ik.2 * (n.choose ik.2 : ℚ)^r) *
        (side reciprocalWeight ik.1 * negativeSide ik.2)^r := by
    rw [reflected_inverse_denominator, inverse_denominator]
    have hrat := factorial_ratio r n ik.1 ik.2 (Finset.mem_antidiagonal.mp hik)
    calc
      _ = PowerSeries.C ((n.factorial : ℚ)^r * (e : ℚ)^ik.2 *
          (ik.1.factorial : ℚ)⁻¹^r * (ik.2.factorial : ℚ)⁻¹^r) *
          (side reciprocalWeight ik.1 * negativeSide ik.2)^r := by
        simp only [map_mul, map_pow, mul_pow]
        ring
      _ = _ := by
        congr 2
        calc
          _ = (e : ℚ)^ik.2 *
            ((n.factorial : ℚ)^r * (ik.1.factorial : ℚ)⁻¹^r *
              (ik.2.factorial : ℚ)⁻¹^r) := by ring
          _ = _ := by rw [hrat]
  unfold restoredPrimitiveRow
  rw [Finset.sum_congr rfl he]
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun ik : ℕ × ℕ =>
    PowerSeries.C ((e : ℚ)^ik.2 * (n.choose ik.2 : ℚ)^r) *
      (side reciprocalWeight ik.1 * negativeSide ik.2)^r)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [rescale_row]
  simp only [neg_one_mul, row, Prod.swap, negativeSide, neg_neg]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul, map_pow, map_intCast, map_natCast,
    Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  ring

/-- Every primitive product recovers the corresponding coefficient of
the actual binomial deformation after factorial restoration. -/
theorem restore_primitive_eq_row (r : ℕ) (e : ℤ) (j n : ℕ) :
    restore r (primitive r (e : ℚ) j) n =
      Polynomial.C ((-1 : ℚ)^j * PowerSeries.coeff j (row e r n reciprocalWeight)) := by
  rw [restore_primitive, ← coeff_restoredPrimitiveRow,
    restoredPrimitiveRow_eq_row, PowerSeries.coeff_rescale]

/-- Exact identification with every ordinary companion, at every
exponent and every companion index. -/
theorem restore_ordinary_primitive (r j n : ℕ) :
    restore r (primitive r (1 : ℚ) (2*j)) n =
      Polynomial.C (ordinaryCompanion r j n) := by
  simpa only [Int.cast_one, ordinaryCompanion, ordinarySeries,
    pow_mul, neg_one_sq, one_pow, one_mul] using
    restore_primitive_eq_row r 1 (2*j) n

/-- Exact identification with every alternating companion after the
signed even pullback `z = -x²`. -/
theorem restore_alternating_primitive (r j n : ℕ) :
    (-1 : ℚ)^n • restore r (primitive r (-1 : ℚ) (2*j)) (2*n) =
      Polynomial.C (alternatingCompanion r j n) := by
  have h := restore_primitive_eq_row r (-1) (2*j) (2*n)
  simp only [Int.cast_neg, Int.cast_one, pow_mul, neg_one_sq, one_pow, one_mul] at h
  rw [h]
  have hc : (-1 : PowerSeries ℚ)^n = PowerSeries.C ((-1 : ℚ)^n) := by simp
  simp only [alternatingCompanion, alternatingSeries]
  rw [hc, PowerSeries.coeff_C_mul, smul_eq_C_mul, ← map_mul]

end
end BinomialPowerSums.SeedBesselCompanionContinuation
