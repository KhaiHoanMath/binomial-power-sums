import BinomialPowerSums.SeedAlternatingPrimitiveContinuation
import BinomialPowerSums.SeedOrdinaryProductRankContinuation

/-!
# The full alternating restored product-image rank

The independent primitive products of both parities detect the entire
image of the `r`th tensor lowering power. Consequently its actual
factorial-restored Bessel-product realization has dimension `r²/4`.
For odd `r`, no nonvanishing assertion about the exceptional invariant
line is used: that line is killed by the indicated lowering power.

This is a statement about the actual product-space realization. The
propagation of scalar seed annihilators to the whole product space
remains a separate global differential-algebraic step.
-/

namespace BinomialPowerSums.SeedAlternatingProductRankContinuation

open TensorChains SeedFactorialContinuation SeedBesselTensorContinuation
  SeedLowerImageContinuation SeedAlternatingPrimitiveContinuation
  SeedOrdinaryProductRankContinuation
noncomputable section

/-- Actual alternating Bessel multiplication is injective on the
image of the `r`th tensor lowering power. -/
theorem alternating_product_image_injective (s : ℕ) :
    Function.Injective ((productMap (s+1) (-1 : ℚ)).comp
      (LinearMap.range (lower ℚ (s+1) ^ (s+1))).subtype) :=
  range_power_restriction_injective (s+1) _ logLinear
    (productMap_logDerivative (s+1) (-1 : ℚ))
    (alternating_surviving_images_linearIndependent s)

/-- Factorial-restored `r`th logarithmic derivatives of all the
alternating Bessel products. -/
def restoredAlternatingProductSpace (r : ℕ) : Submodule ℚ (LogSeries ℚ) :=
  Submodule.map ((restoreLinear r).comp (productMap r (-1 : ℚ)))
    (LinearMap.range (lower ℚ r ^ r))

theorem mem_restoredAlternatingProductSpace_iff (r : ℕ) (f : LogSeries ℚ) :
    f ∈ restoredAlternatingProductSpace r ↔
      ∃ v : Space ℚ r, restore r (logDerivative^[r] (productMap r (-1 : ℚ) v)) = f := by
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨v, ?_⟩
    rw [productMap_iterate]
    rfl
  · rintro ⟨v, rfl⟩
    refine ⟨(lower ℚ r ^ r) v, ⟨v, rfl⟩, ?_⟩
    rw [productMap_iterate]
    rfl

/-- The sharp alternating product-space dimension holds for every
positive exponent, without a Galois-group or simplicity premise. -/
theorem restoredAlternatingProductSpace_finrank (s : ℕ) :
    Module.finrank ℚ (restoredAlternatingProductSpace (s+1)) = (s+1)^2/4 := by
  let r := s+1
  let T := LinearMap.range (lower ℚ r ^ r)
  let F := ((restoreLinear r).comp (productMap r (-1 : ℚ))).comp T.subtype
  have hi : Function.Injective F := by
    intro v w h
    exact alternating_product_image_injective s (restore_injective r h)
  have hrange : LinearMap.range F = restoredAlternatingProductSpace r := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  rw [← hrange, LinearMap.finrank_range_of_inj hi]
  exact (rank_full ℚ r).trans (ChainDimensions.tensor_sum r)

end
end BinomialPowerSums.SeedAlternatingProductRankContinuation
