import BinomialPowerSums.SignedFreedomTowerReplace
import BinomialPowerSums.SignedFreedomTowerLimit

/-!
# Normalized coordinates at the selected signed indices

The terminal and earlier rows enter the family at different stages.
The prefix construction recovers both sets of normalized coordinates
while retaining the supplied invariant family.
-/

namespace BinomialPowerSums.SignedFreedom.Tower

open PowerSeries PrimeJet CompanionJets Coincident HarmonicDigits SignedHarmonicDigits
open SignedPrescribed WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

variable {ι κ ν : Type*}

/-- The signed row family together with auxiliary invariants. The
exponent used is `s i + 1`. -/
def rows (s j : ι → ℕ) (a : κ → ι) (k : κ → ℕ) (v : ν → ℚ⟦X⟧) :
    ι ⊕ (κ ⊕ ν) → L :=
  Sum.elim (fun i => rationalLift (HalfBlocks.row (s i) (j i)))
    (Sum.elim (fun i => rationalLift (HalfBlocks.row (s (a i)) (k i)))
      (fun i => rationalLift (v i)))

theorem coordinates_of_start (s j : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hj : ∀ i,0 < j i)
    (hw : ∀ i,j i < (s i+1)/2) (a : κ → ι) (k : κ → ℕ)
    (hk : ∀ i,2 ≤ k i) (hkj : ∀ i,k i < j (a i)) (hinj : Function.Injective k)
    (v : ν → ℚ⟦X⟧) (hv : ∀ m,2 ≤ m → ∀ i, First (2*m-1) (v i) 0)
    (hi : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (stage s j 1 i))
      (fun i => rationalLift (v i)))) :
    AlgebraicIndependent E
      (Sum.elim (fun i => rationalLift (coordinate (s i) (j i)))
        (Sum.elim (fun i => rationalLift (extra s a k i)) (fun i => rationalLift (v i)))) := by
    refine limit_of_prefixes (K:=E) (A:=L) j k (fun i => rationalLift (coordinate (s i) (j i)))
      (fun i => rationalLift (extra s a k i)) (fun i => rationalLift (v i))
      (fun n i => rationalLift (stage s j n i)) ?_ ?_
    · intro n i hni
      rw [stage,if_pos hni]
    · exact prefixes s j hs hj hw a k hk hkj hinj v hv hi

end
end BinomialPowerSums.SignedFreedom.Tower
