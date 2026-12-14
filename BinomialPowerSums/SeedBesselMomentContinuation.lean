import BinomialPowerSums.SeedBesselProductContinuation
import BinomialPowerSums.TensorChainsSystem

/-!
# The actual moment array is the restored holomorphic Bessel tensor

Every entry of the moment array used in the compressed differential
system is identified with the factorial-restored Cauchy product of
Euler derivatives of the holomorphic Bessel vectors. The exponents
and the scalar sign parameter are arbitrary.
-/

namespace BinomialPowerSums.SeedBesselMomentContinuation

open Polynomial Finset TensorChains SeedFactorialContinuation
  SeedBesselBasisContinuation SeedBesselProductContinuation
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem convolution_range (f g : LogSeries K) (n : ℕ) :
    convolution f g n = ∑ k ∈ Finset.range (n+1), f (n-k) * g k := by
  unfold convolution
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun ik : ℕ × ℕ => f ik.1 * g ik.2),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- Euler derivatives of the holomorphic Bessel vector multiply its
`n`th coefficient by the expected power of `n`. -/
theorem euler_basis_zero (r a : ℕ) (ε : K) (n : ℕ) :
    eulerAction (X ^ a) (basisSeries r ε 0) n =
      Polynomial.C ((n : K)^a * ε^n / (n.factorial : K)^r) := by
  rw [eulerAction, basisSeries_zero_coefficient, action_constant,
    coeff_zero_eq_eval_zero]
  simp only [pow_comp, X_comp, eval_pow, eval_add, eval_X, eval_C, zero_add]
  congr 1
  ring

/-- Every actual moment, including the derivative exponents, is the
coefficient of the corresponding restored tensor product. -/
theorem restore_euler_product_eq_moment (r a b : ℕ) (ε : K) (n : ℕ) :
    restore r
      (convolution (eulerAction (X ^ a) (basisSeries r 1 0))
        (eulerAction (X ^ b) (basisSeries r ε 0))) n =
      Polynomial.C (moment ε r n a b) := by
  change action (factorialPolynomial n ^ r) _ = _
  rw [convolution_range, map_sum, moment, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [euler_basis_zero, euler_basis_zero, one_pow, mul_one, ← map_mul,
    action_constant, coeff_zero_eq_eval_zero, eval_pow, factorialPolynomial_eval_zero]
  congr 1
  have hb : (n.factorial : K)^r /
      (((n-k).factorial : K)^r * (k.factorial : K)^r) = (n.choose k : K)^r := by
    rw [Nat.cast_choose K hkn, div_pow, mul_pow]
    congr 1
    ring
  calc
    _ = ((n.factorial : K)^r /
        (((n-k).factorial : K)^r * (k.factorial : K)^r)) *
        (ε^k * ((n-k : ℕ) : K)^a * (k : K)^b) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [hb]; ring

/-- The complete finite moment array is the restored array of
holomorphic Bessel jet products. -/
theorem moments_eq_restored_products (r n : ℕ) (ε : K) (a b : Fin r) :
    Polynomial.C (moments ε r n a b) =
      restore r
        (convolution (eulerAction (X ^ a.val) (basisSeries r 1 0))
          (eulerAction (X ^ b.val) (basisSeries r ε 0))) n :=
  (restore_euler_product_eq_moment r a.val b.val ε n).symm

end
end BinomialPowerSums.SeedBesselMomentContinuation
