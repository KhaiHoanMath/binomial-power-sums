import BinomialPowerSums.SeedScalarCompatibilityContinuation
import BinomialPowerSums.SeedAlternatingPrimitiveContinuation
import BinomialPowerSums.SeedOrdinaryProductRankContinuation

/-!
# Primitive independence over every characteristic-zero coefficient field

The rational coefficient identities are natural under scalar extension.
Projecting a hypothetical relation onto rational basis coordinates gives
the required independence of the actual Bessel products over every
characteristic-zero field, including the complex constant field.
-/

namespace BinomialPowerSums.SeedScalarPrimitiveContinuation

open TensorChains SeedBesselProductContinuation SeedBesselTensorContinuation
  SeedScalarCompatibilityContinuation SeedSymmetricImageContinuation SeedLowerImageContinuation
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [CharZero K]

/-- Every finite ordinary primitive family is independent over the full
coefficient field, not only over its rational prime subfield. -/
theorem ordinary_primitives_linearIndependent (s q : ℕ) :
    LinearIndependent K (fun j : Fin q => primitive (s+1) (1 : K) (2*j.val)) := by
  have h := independent_mapSeries (K := K)
    (fun j : Fin q => primitive (s+1) (1 : ℚ) (2*j.val))
    (SeedOrdinaryProductRankContinuation.ordinary_primitives_linearIndependent s q)
  simpa only [mapSeries_primitive, map_one] using h

/-- Every even primitive chain bottom has an independent actual image. -/
theorem ordinary_bottom_images_linearIndependent (s : ℕ) :
    LinearIndependent K (fun j : EvenIndex (s+1) =>
      productMap (s+1) (1 : K) (bottom K j.val)) := by
  classical
  have hq : LinearIndependent ℚ (fun j : EvenIndex (s+1) =>
      primitive (s+1) (1 : ℚ) j.val.val) := by
    simpa only [productMap_bottom] using
      SeedOrdinaryProductRankContinuation.ordinary_bottom_images_linearIndependent s
  have h := independent_mapSeries (K := K) _ hq
  simpa only [mapSeries_primitive, map_one, productMap_bottom] using h

/-- All surviving signed chains, including both parities, have independent
actual primitive images over the full coefficient field. -/
theorem alternating_surviving_images_linearIndependent (s : ℕ) :
    LinearIndependent K (fun j : SurvivingIndex (s+1) (s+1) =>
      productMap (s+1) (-1 : K) (bottom K j.val)) := by
  classical
  have hq : LinearIndependent ℚ (fun j : SurvivingIndex (s+1) (s+1) =>
      primitive (s+1) (-1 : ℚ) j.val.val) := by
    simpa only [productMap_bottom] using
      SeedAlternatingPrimitiveContinuation.alternating_surviving_images_linearIndependent s
  have h := independent_mapSeries (K := K) _ hq
  simpa only [mapSeries_primitive, map_neg, map_one, productMap_bottom] using h

end
end BinomialPowerSums.SeedScalarPrimitiveContinuation
