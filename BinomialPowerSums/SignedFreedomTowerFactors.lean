import BinomialPowerSums.SignedFreedomTowerStep

/-!
# Polynomial recovery of the cross term

The inverse normalization multiplies a coordinate by a seed, the
variable and a rational scalar. In particular the cross term is
polynomial in the two normalized rows and their two velocities over
the seed field.
-/

namespace BinomialPowerSums.SignedFreedom.Tower

open PowerSeries PrimeJet CompanionJets Coincident HarmonicDigits SignedHarmonicDigits
open SignedPrescribed WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

variable {ι κ ν : Type*}

private theorem row_eq (s j : ℕ) (hw : j < (s+1)/2) (hj : 0 < j) :
    HalfBlocks.row s j =
      C (((s:ℚ)+1)*HalfBlocks.amp s j) * X * HalfBlocks.F s * coordinate s j := by
  let c := ((s:ℚ)+1)*HalfBlocks.amp s j
  have hne : c ≠ 0 := mul_ne_zero (by positivity) (HalfBlocks.amp_pos hw).ne'
  symm
  calc
    _ = (C c * C c⁻¹) * (HalfBlocks.F s * halfInverse s) * (shiftedRow s j * X) := by
      dsimp only [coordinate,c]
      ring
    _ = _ := by rw [← map_mul,mul_inv_cancel₀ hne,map_one,half_seed_inverse,one_mul,
        one_mul,shifted_row_eq s j hj]

private theorem harmonic_eq (s : ℕ) :
    HalfBlocks.H s = C ((s:ℚ)+1) * HalfBlocks.F s * halfReduced s := by
  have hs : (s:ℚ)+1 ≠ 0 := by positivity
  symm
  calc
    _ = (C ((s:ℚ)+1) * C (1/((s:ℚ)+1))) * (HalfBlocks.F s * halfNormalized s) := by
      rw [halfReduced]
      ring
    _ = _ := by rw [← map_mul, mul_one_div_cancel hs,map_one,one_mul,half_seed_normalized]

theorem cross_mem (A : Subalgebra E L) (s t j : ℕ) (hs : 3 ≤ s) (hst : s < t)
    (hj : 2 ≤ j) (hw : j < (s+1)/2)
    (hxs : rationalLift (coordinate s j) ∈ A)
    (hxt : rationalLift (coordinate t j) ∈ A)
    (hus : rationalLift (halfReduced s) ∈ A)
    (hut : rationalLift (halfReduced t) ∈ A) :
    rationalLift (HalfBlocks.cross s t j) ∈ A := by
  have hc (q : ℚ) : rationalLift (C q) ∈ A := by
    rw [rationalLift_C]
    exact A.algebraMap_mem (⟨_,SubfieldClass.ratCast_mem E q⟩ : E)
  have hF (r : ℕ) (hr : 2 ≤ r) : rationalLift (HalfBlocks.F r) ∈ A :=
    A.algebraMap_mem (⟨_,half_seed_field r hr⟩ : E)
  have hX : rationalLift (X : ℚ⟦X⟧) ∈ A := by
    have h : rationalLift (X : ℚ⟦X⟧) ∈ E := by
      simpa only [rationalLift_apply,liftQ,PowerSeries.map_X] using
        FullPrimeBlocks.seedCoefficientRing_field FullPrimeBlocks.seedCoefficientRing_X
    exact A.algebraMap_mem (⟨_,h⟩ : E)
  have hFs := hF s (by omega)
  have hFt := hF t (by omega)
  rw [HalfBlocks.cross,row_eq s j hw (by omega),row_eq t j (by omega) (by omega),
    harmonic_eq t,harmonic_eq s]
  simp only [map_mul,map_sub]
  exact A.sub_mem
    (A.mul_mem (hc _) (A.mul_mem (A.mul_mem (A.mul_mem (A.mul_mem (A.mul_mem (hc _) (hc _)) hX) hFs) hxs)
      (A.mul_mem (A.mul_mem (hc _) hFt) hut)))
    (A.mul_mem (hc _) (A.mul_mem (A.mul_mem (A.mul_mem (A.mul_mem (A.mul_mem (hc _) (hc _)) hX) hFt) hxt)
      (A.mul_mem (A.mul_mem (hc _) hFs) hus)))


end
end BinomialPowerSums.SignedFreedom.Tower
