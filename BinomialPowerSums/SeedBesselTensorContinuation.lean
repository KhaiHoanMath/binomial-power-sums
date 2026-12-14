import BinomialPowerSums.SeedBesselProductContinuation
import BinomialPowerSums.TensorChainsRank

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
set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [CharZero K]

/-- Logarithmic differentiation as a linear endomorphism. -/
def logLinear : Module.End K (LogSeries K) where
  toFun := logDerivative
  map_add' f g := by funext n; exact derivative.map_add _ _
  map_smul' c f := by funext n; exact derivative.map_smul c _

/-- One standard tensor, expressed directly in the array type. -/
def tensorSingle {r : ℕ} (a b : Fin r) (c : K) : Space K r :=
  fun i j => if a = i ∧ b = j then c else 0

omit [CharZero K] in
theorem tensor_sum_single {r : ℕ} (v : Space K r) :
    (∑ a, ∑ b, tensorSingle a b (v a b)) = v := by
  ext i j
  simp [tensorSingle, ite_and]

/-- The multiplication map from tensor coefficient arrays to the
actual Cauchy products of canonical Bessel solutions. -/
def productMap (r : ℕ) (ε : K) : Space K r →ₗ[K] LogSeries K where
  toFun v := ∑ a, ∑ b, v a b •
    convolution (basisSeries r 1 a.val) (basisSeries r ε b.val)
  map_add' v w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem productMap_apply (r : ℕ) (ε : K) (v : Space K r) :
    productMap r ε v = ∑ a, ∑ b, v a b •
      convolution (basisSeries r 1 a.val) (basisSeries r ε b.val) := rfl

@[simp] theorem productMap_single (r : ℕ) (ε : K) (a b : Fin r) (c : K) :
    productMap r ε (tensorSingle a b c) =
      c • convolution (basisSeries r 1 a.val) (basisSeries r ε b.val) := by
  simp [productMap_apply, tensorSingle, ite_and, ite_smul]

omit [CharZero K] in
private theorem lower_single_left {r : ℕ} (a b i j : Fin r) (c : K) :
    (if h : i.val + 1 < r then tensorSingle a b c ⟨i.val + 1, h⟩ j else 0) =
      (if h : 0 < a.val then tensorSingle ⟨a.val - 1, by omega⟩ b c i j else 0) := by
  simp only [tensorSingle, Fin.ext_iff]
  split_ifs <;> first | rfl | exfalso; omega

omit [CharZero K] in
private theorem lower_single_right {r : ℕ} (a b i j : Fin r) (c : K) :
    (if h : j.val + 1 < r then tensorSingle a b c i ⟨j.val + 1, h⟩ else 0) =
      (if h : 0 < b.val then tensorSingle a ⟨b.val - 1, by omega⟩ c i j else 0) := by
  simp only [tensorSingle, Fin.ext_iff]
  split_ifs <;> first | rfl | exfalso; omega

omit [CharZero K] in
/-- The lowering map on one tensor basis vector, with the exact edge
conventions of the array implementation. -/
theorem lower_single {r : ℕ} (a b : Fin r) (c : K) :
    lower K r (tensorSingle a b c) =
      (if h : 0 < a.val then tensorSingle ⟨a.val - 1, by omega⟩ b c else 0) +
      (if h : 0 < b.val then tensorSingle a ⟨b.val - 1, by omega⟩ c else 0) := by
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
  apply LinearMap.ext
  intro v
  conv_lhs => rw [← tensor_sum_single v]
  conv_rhs => rw [← tensor_sum_single v]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [LinearMap.comp_apply, productMap_single, map_smul]
  change v a b • logDerivative
    (convolution (basisSeries r 1 a.val) (basisSeries r ε b.val)) = _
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
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  unfold primitive
  refine Finset.sum_bij' (fun (ab : Fin r × Fin r) _ => (ab.1.val, ab.2.val))
    (fun (ab : ℕ × ℕ) hab =>
      (⟨ab.1, by have := Finset.mem_antidiagonal.mp hab; omega⟩,
        ⟨ab.2, by have := Finset.mem_antidiagonal.mp hab; omega⟩)) ?_ ?_ ?_ ?_ ?_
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
