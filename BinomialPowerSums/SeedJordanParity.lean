import BinomialPowerSums.SeedJordanTurn

/-!
# Parity of all restored alternating chains

The deck involution of the quadratic cover interchanges the two Bessel
factors. On an entire chain its eigenvalue is the sign of the bottom
degree. This includes the positive logarithmic degrees.
-/

namespace BinomialPowerSums.SeedJordan

open Finset TensorChains SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselProductContinuation SeedBesselTensorContinuation SeedScalarTaylorContinuation
noncomputable section

variable {K : Type*} [Field K] {r : ℕ}

theorem scaleX_restore (a : K) (r : ℕ) (f : LogSeries K) :
    scaleX a (restore r f) = restore r (scaleX a f) := by
  funext n
  exact ((action (factorialPolynomial n ^ r)).map_smul (a ^ n) (f n)).symm

theorem scaleX_convolution (a : K) (f g : LogSeries K) :
    scaleX a (convolution f g) = convolution (scaleX a f) (scaleX a g) := by
  funext n
  change a ^ n • (∑ ij ∈ antidiagonal n, f ij.1 * g ij.2) = _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  change a ^ n • (f ij.1 * g ij.2) = a ^ ij.1 • f ij.1 * a ^ ij.2 • g ij.2
  rw [← Finset.mem_antidiagonal.mp hij, pow_add, mul_smul_mul_comm]

private theorem convolution_comm (f g : LogSeries K) :
    convolution f g = convolution g f := by
  funext n
  rw [convolution, ← Finset.Nat.sum_antidiagonal_swap, convolution]
  apply Finset.sum_congr rfl
  intro ij _
  exact mul_comm _ _

variable [CharZero K]

theorem scaleX_basisSeries (a ε : K) (r k : ℕ) :
    scaleX a (basisSeries r ε k) = basisSeries r (a * ε) k := by
  apply restore_injective r
  rw [← scaleX_restore]
  funext n
  change a ^ n • restore r (lift r ε (dividedPower k)) n =
    restore r (lift r (a * ε) (dividedPower k)) n
  rw [restore_lift, restore_lift, mul_pow, smul_smul]

theorem scaleX_productMap (v : Space K r) :
    scaleX (-1) (productMap r (-1) v) = productMap r (-1) (swap K r v) := by
  rw [productMap_apply, productMap_apply, map_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, scaleX_convolution, scaleX_basisSeries, scaleX_basisSeries,
    mul_one, neg_mul_neg, one_mul, convolution_comm]
  rfl

/-- Each signed restored tensor chain is isotypic for the involution. -/
theorem alternating_parity (j : Fin r) (k : ℕ) :
    scaleX (-1) (restoredMap r (-1 : K) (chain K j k)) =
      (-1 : K) ^ j.val • restoredMap r (-1) (chain K j k) := by
  change scaleX (-1) (restore r (productMap r (-1) (chain K j k))) =
    (-1 : K) ^ j.val • restore r (productMap r (-1) (chain K j k))
  rw [scaleX_restore, scaleX_productMap, swap_chain, map_smul]
  funext n
  exact (action _).map_smul _ _

/-- Intertwining for the actual restored chains, with all powers of
the logarithmic derivative. -/
theorem restored_power (ε : K) (v : Space K r) (k : ℕ) :
    (logLinear ^ k) (restoredMap r ε v) =
      restoredMap r ε ((lower K r ^ k) v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    exact restoredMap_logDerivative _ _ _

end
end BinomialPowerSums.SeedJordan
