import BinomialPowerSums.SeedBesselProductContinuation
import BinomialPowerSums.TensorChainsRank
import Mathlib.Data.Matrix.Basis

/-!
# The actual Bessel multiplication map and the tensor lowering operator

The normalized formal Bessel basis defines a multiplication map from
the same finite array space used in the seed-order upper bound. This
map intertwines differentiation in the logarithm with the existing
tensor lowering map. Thus the finite Jordan chains and the actual
formal products are connected by a proved linear map.
-/

namespace BinomialPowerSums.SeedBesselTensorContinuation

open Polynomial Finset SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselProductContinuation TensorChains
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Logarithmic differentiation as a linear endomorphism. -/
def logLinear : Module.End K (LogSeries K) where
  toFun := logDerivative
  map_add' f g := by funext n; exact derivative.map_add _ _
  map_smul' c f := by funext n; exact derivative.map_smul c _

/-- The multiplication map from tensor coefficient arrays to the
actual Cauchy products of canonical Bessel solutions. -/
def productMap (r : ℕ) (ε : K) : Space K r →ₗ[K] LogSeries K :=
  Matrix.liftLinear K (fun a b : Fin r =>
    LinearMap.toSpanSingleton K (LogSeries K)
      (convolution (basisSeries r 1 a.val) (basisSeries r ε b.val)))

theorem productMap_apply (r : ℕ) (ε : K) (v : Space K r) :
    productMap r ε v = ∑ a, ∑ b, v a b •
      convolution (basisSeries r 1 a.val) (basisSeries r ε b.val) := by
  rw [productMap, Matrix.liftLinear_apply]
  rfl

@[simp] theorem productMap_single (r : ℕ) (ε : K) (a b : Fin r) (c : K) :
    productMap r ε (Matrix.single a b c) =
      c • convolution (basisSeries r 1 a.val) (basisSeries r ε b.val) := by
  rw [productMap, Matrix.liftLinear_single]
  rfl

omit [CharZero K] in
private theorem lower_single_left {r : ℕ} (a b i j : Fin r) (c : K) :
    (if h : i.val + 1 < r then Matrix.single a b c ⟨i.val + 1, h⟩ j else 0) =
      (if h : 0 < a.val then Matrix.single ⟨a.val - 1, by omega⟩ b c i j else 0) := by
  simp only [Matrix.single_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | exfalso; omega

omit [CharZero K] in
private theorem lower_single_right {r : ℕ} (a b i j : Fin r) (c : K) :
    (if h : j.val + 1 < r then Matrix.single a b c i ⟨j.val + 1, h⟩ else 0) =
      (if h : 0 < b.val then Matrix.single a ⟨b.val - 1, by omega⟩ c i j else 0) := by
  simp only [Matrix.single_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | exfalso; omega

/-- The lowering map on one tensor basis vector, with the exact edge
conventions of the array implementation. -/
omit [CharZero K] in
theorem lower_single {r : ℕ} (a b : Fin r) (c : K) :
    lower K r (Matrix.single a b c) =
      (if h : 0 < a.val then Matrix.single ⟨a.val - 1, by omega⟩ b c else 0) +
      (if h : 0 < b.val then Matrix.single a ⟨b.val - 1, by omega⟩ c else 0) := by
  ext i j
  rw [lower_apply, lower_single_left, lower_single_right]
  split_ifs <;> rfl

private theorem logDerivative_basisSeries_pred (r : ℕ) (ε : K) (a : ℕ) :
    logDerivative (basisSeries r ε a) =
      if 0 < a then basisSeries r ε (a - 1) else 0 := by
  cases a with
  | zero => simp
  | succ a => simp only [Nat.zero_lt_succ, if_true, Nat.add_sub_cancel,
      logDerivative_basisSeries_succ]

omit [CharZero K] in
private theorem convolution_zero_left (g : LogSeries K) : convolution 0 g = 0 := by
  funext n
  simp [convolution]

omit [CharZero K] in
private theorem convolution_zero_right (f : LogSeries K) : convolution f 0 = 0 := by
  funext n
  simp [convolution]

/-- The actual multiplication map intertwines the complete tensor
lowering operator with differentiation in the logarithm. -/
theorem productMap_intertwines (r : ℕ) (ε : K) :
    logLinear.comp (productMap r ε) = (productMap r ε).comp (lower K r) := by
  apply Matrix.ext_linearMap
  intro a b
  apply LinearMap.ext
  intro c
  simp only [LinearMap.comp_apply, Matrix.singleLinearMap_apply, productMap_single,
    map_smul, logLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [logDerivative_convolution, logDerivative_basisSeries_pred,
    logDerivative_basisSeries_pred, lower_single]
  split_ifs <;> simp only [map_add, productMap_single, map_zero,
    convolution_zero_left, convolution_zero_right, zero_add, add_zero,
    smul_add, smul_zero]

theorem productMap_logDerivative (r : ℕ) (ε : K) (v : Space K r) :
    logDerivative (productMap r ε v) = productMap r ε (lower K r v) :=
  congrArg (fun F : Space K r →ₗ[K] LogSeries K => F v) (productMap_intertwines r ε)

/-- Every power of the finite lowering map computes the corresponding
logarithmic derivative of the actual Bessel product. -/
theorem productMap_iterate (r k : ℕ) (ε : K) (v : Space K r) :
    logDerivative^[k] (productMap r ε v) = productMap r ε ((lower K r ^ k) v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, productMap_logDerivative,
      pow_succ', Module.End.mul_apply]

/-- The finite primitive arrays map to the explicit antidiagonal
products whose restored coefficients are the actual companions. -/
theorem productMap_bottom (r : ℕ) (ε : K) (j : Fin r) :
    productMap r ε (bottom K j) = primitive r ε j.val := by
  classical
  rw [productMap_apply]
  simp only [bottom, ite_smul, zero_smul]
  rw [← Fintype.sum_prod_type, ← Finset.sum_filter]
  unfold primitive
  apply Finset.sum_bij' (fun ab _ => (ab.1.val, ab.2.val))
    (fun ab hab =>
      (⟨ab.1, by have := Finset.mem_antidiagonal.mp hab; omega⟩,
        ⟨ab.2, by have := Finset.mem_antidiagonal.mp hab; omega⟩))
  · intro ab hab
    exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hab).2
  · intro ab hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_antidiagonal.mp hab⟩
  · intro ab _
    apply Prod.ext <;> apply Fin.ext <;> rfl
  · intro ab _
    rfl
  · intro ab _
    rfl

end
end BinomialPowerSums.SeedBesselTensorContinuation
