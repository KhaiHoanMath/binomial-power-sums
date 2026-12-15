import BinomialPowerSums.SignedFreedomTowerReplace
import BinomialPowerSums.SignedFreedomTowerCoordinates

/-!
# Removing the signed normalizations

The signed coordinates are polynomial in the corresponding original
rows over the seed field. Apply coordinatewise recovery to the terminal
and earlier rows while keeping the auxiliary family fixed.
-/

namespace BinomialPowerSums.SignedFreedom.Tower

open PowerSeries PrimeJet CompanionJets Coincident HarmonicDigits SignedHarmonicDigits
open SignedPrescribed WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

set_option maxHeartbeats 120000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

variable {ι κ ν : Type*}

private theorem convert_two {K A : Type*} [Field K] [Field A] [Algebra K A]
    (x g : ι → A) (y h : κ → A) (w : ν → A)
    (hf : AlgebraicIndependent K (Sum.elim x (Sum.elim y w)))
    (h₁ : ∀ (B : Subalgebra K A) i, g i ∈ B → x i ∈ B)
    (h₂ : ∀ (B : Subalgebra K A) i, h i ∈ B → y i ∈ B) :
    AlgebraicIndependent K (Sum.elim g (Sum.elim h w)) := by
  refine replace_each _ _ hf ?_
  rintro B (i|(i|i))
  · exact h₁ B i
  · exact h₂ B i
  · exact id

theorem coordinates_to_rows (s j : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hj : ∀ i,0 < j i)
    (a : κ → ι) (k : κ → ℕ) (hk : ∀ i,2 ≤ k i) (v : ν → ℚ⟦X⟧)
    (hf : AlgebraicIndependent E
      (Sum.elim (fun i => rationalLift (coordinate (s i) (j i)))
        (Sum.elim (fun i => rationalLift (extra s a k i)) (fun i => rationalLift (v i))))) :
    AlgebraicIndependent E (rows s j a k v) := by
  have hsi (i : ι) : 2 ≤ s i := (le_trans (by decide) (hs i))
  have hk' (i : κ) : 0 < k i := (lt_of_lt_of_le (by decide) (hk i))
  exact convert_two (K:=E) (A:=L)
    (fun i => rationalLift (coordinate (s i) (j i)))
    (fun i => rationalLift (HalfBlocks.row (s i) (j i)))
    (fun i => rationalLift (coordinate (s (a i)) (k i)))
    (fun i => rationalLift (HalfBlocks.row (s (a i)) (k i)))
    (fun i => rationalLift (v i)) hf
    (fun B i => coordinate_mem B (s i) (j i) (hsi i) (hj i))
    (fun B i => coordinate_mem B (s (a i)) (k i) (hsi (a i)) (hk' i))

end
end BinomialPowerSums.SignedFreedom.Tower
