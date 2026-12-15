import BinomialPowerSums.SeedScalarPrimitiveContinuation

/-!
# Sharp characteristic-zero dimensions of the actual restored Bessel product images

Primitive independence holds over every characteristic-zero field. The finite chain argument
therefore proves injectivity of actual Bessel multiplication on
the symmetric square, and on the relevant signed lowering image. This
proves both sharp product-space dimensions over every characteristic-zero
coefficient field for every positive exponent.

No scalar seed-annihilator propagation or differential Galois-group
identification is assumed or concluded by these image statements.
-/

namespace BinomialPowerSums.SeedScalarProductRankContinuation

open Polynomial Finset TensorChains SeedFactorialContinuation
  SeedBesselTensorContinuation SeedSymmetricImageContinuation
  SeedLowerImageContinuation SeedScalarPrimitiveContinuation
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Actual Bessel multiplication is injective on the full ordinary
symmetric square, uniformly in the positive exponent. -/
theorem ordinary_product_injective (s : ℕ) :
    Function.Injective ((productMap (s+1) (1 : K)).comp (symmetric K (s+1)).subtype) :=
  symmetric_restriction_injective _ logLinear
    (productMap_logDerivative (s+1) (1 : K))
    (ordinary_bottom_images_linearIndependent s)

/-- Factorial restoration as a linear map on all log series. -/
def restoreLinear (r : ℕ) : LogSeries K →ₗ[K] LogSeries K where
  toFun := restore r
  map_add' f g := by funext n; exact (action _).map_add _ _
  map_smul' c f := by funext n; exact (action _).map_smul c _

/-- The actual restored logarithmic product space appearing in the
lower-order argument of the manuscript. -/
def restoredProductSpace (r : ℕ) : Submodule K (LogSeries K) :=
  Submodule.map ((restoreLinear r).comp (productMap r (1 : K)))
    (Submodule.map (lower K r ^ r) (symmetric K r))

theorem mem_restoredProductSpace_iff (r : ℕ) (f : LogSeries K) :
    f ∈ restoredProductSpace r ↔
      ∃ v ∈ symmetric K r,
        restore r (logDerivative^[r] (productMap r (1 : K) v)) = f := by
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [productMap_iterate]
    rfl
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(lower K r ^ r) v, ⟨v, hv, rfl⟩, ?_⟩
    rw [productMap_iterate]
    rfl

omit [CharZero K] in
private theorem lower_power_symmetric (r p : ℕ) :
    Submodule.map (lower K r ^ p) (symmetric K r) ≤ symmetric K r := by
  have hc (v : Space K r) : swap K r (lower K r v) = lower K r (swap K r v) := by
    ext a b
    exact add_comm _ _
  have hp (v : Space K r) :
      swap K r ((lower K r ^ p) v) = (lower K r ^ p) (swap K r v) := by
    induction p with
    | zero => rfl
    | succ p ih => rw [pow_succ', Module.End.mul_apply, hc, ih, Module.End.mul_apply]
  rintro _ ⟨v, hv, rfl⟩
  change swap K r ((lower K r ^ p) v) - (lower K r ^ p) v = 0
  have hv' : swap K r v = v := by
    exact sub_eq_zero.mp hv
  rw [hp, hv', sub_self]

/-- The sharp ordinary product-space dimension is unconditional in
every positive exponent. -/
theorem restoredProductSpace_finrank (s : ℕ) :
    Module.finrank K (restoredProductSpace (K := K) (s+1)) = (s+2)^2/8 := by
  let r := s+1
  let T := Submodule.map (lower K r ^ r) (symmetric K r)
  let F := ((restoreLinear r).comp (productMap r (1 : K))).comp T.subtype
  have hi : Function.Injective F := by
    intro v w h
    have h₁ : productMap r (1 : K) v.val = productMap r (1 : K) w.val :=
      restore_injective r h
    have h₂ : (⟨v.val, lower_power_symmetric r r v.prop⟩ : symmetric K r) =
        ⟨w.val, lower_power_symmetric r r w.prop⟩ :=
      ordinary_product_injective s h₁
    exact Subtype.ext (congrArg (fun x : symmetric K r => x.val) h₂)
  have hrange : LinearMap.range F = restoredProductSpace r := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  rw [← hrange, LinearMap.finrank_range_of_inj hi]
  exact (rank_symmetric K r).trans (ChainDimensions.symmetric_sum r)


/-- Actual alternating Bessel multiplication is injective on the
image of the `r`th tensor lowering power. -/
theorem alternating_product_image_injective (s : ℕ) :
    Function.Injective ((productMap (s+1) (-1 : K)).comp
      (LinearMap.range (lower K (s+1) ^ (s+1))).subtype) :=
  range_power_restriction_injective (s+1) _ logLinear
    (productMap_logDerivative (s+1) (-1 : K))
    (alternating_surviving_images_linearIndependent s)

/-- Factorial-restored `r`th logarithmic derivatives of all the
alternating Bessel products. -/
def restoredAlternatingProductSpace (r : ℕ) : Submodule K (LogSeries K) :=
  Submodule.map ((restoreLinear r).comp (productMap r (-1 : K)))
    (LinearMap.range (lower K r ^ r))

theorem mem_restoredAlternatingProductSpace_iff (r : ℕ) (f : LogSeries K) :
    f ∈ restoredAlternatingProductSpace r ↔
      ∃ v : Space K r, restore r (logDerivative^[r] (productMap r (-1 : K) v)) = f := by
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨v, ?_⟩
    rw [productMap_iterate]
    rfl
  · rintro ⟨v, rfl⟩
    refine ⟨(lower K r ^ r) v, ⟨v, rfl⟩, ?_⟩
    rw [productMap_iterate]
    rfl

/-- The sharp alternating product-space dimension holds for every
positive exponent, without a Galois-group or simplicity premise. -/
theorem restoredAlternatingProductSpace_finrank (s : ℕ) :
    Module.finrank K (restoredAlternatingProductSpace (K := K) (s+1)) = (s+1)^2/4 := by
  let r := s+1
  let T := LinearMap.range (lower K r ^ r)
  let F := ((restoreLinear r).comp (productMap r (-1 : K))).comp T.subtype
  have hi : Function.Injective F := by
    intro v w h
    exact alternating_product_image_injective s (restore_injective r h)
  have hrange : LinearMap.range F = restoredAlternatingProductSpace r := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  rw [← hrange, LinearMap.finrank_range_of_inj hi]
  exact (rank_full K r).trans (ChainDimensions.tensor_sum r)


end
end BinomialPowerSums.SeedScalarProductRankContinuation
