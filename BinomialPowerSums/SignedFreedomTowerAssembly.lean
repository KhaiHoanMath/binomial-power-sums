import BinomialPowerSums.SignedFreedomTowerRows
import BinomialPowerSums.SignedFreedomTowerPairs

/-!
# Recurring signed companions with an invariant family

Two recurring companions are allowed at every selected index
from two onwards. One may also specify just a single companion
at each such index without supplying a second exponent.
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

/-- Starting at level one, recover one extra row at each selected
higher index while preserving all terminal rows. -/
theorem rows_of_start (s j : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hj : ∀ i,0 < j i)
    (hw : ∀ i,j i < (s i+1)/2) (a : κ → ι) (k : κ → ℕ)
    (hk : ∀ i,2 ≤ k i) (hkj : ∀ i,k i < j (a i)) (hinj : Function.Injective k)
    (v : ν → ℚ⟦X⟧) (hv : ∀ m,0 < m → ∀ i,∃ u,First (2*m-1) (v i) u)
    (hi : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (stage s j 1 i))
      (fun i => rationalLift (v i)))) :
    AlgebraicIndependent E (rows s j a k v) := by
  have hv' (m : ℕ) (hm : 2 ≤ m) (i) : First (2*m-1) (v i) 0 :=
    (hv 1 (by decide) i).choose_spec.raise (by omega)
  exact coordinates_to_rows s j hs hj a k hk v
    (coordinates_of_start s j hs hj hw a k hk hkj hinj v hv' hi)

/-- Starting at level one, recover a pair of extra rows at each
selected higher index. Each member must occur before its own terminal
row, so both velocities are still available at that level. -/
theorem pairs_of_start (s j : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hj : ∀ i,0 < j i)
    (hw : ∀ i,j i < (s i+1)/2) (a b : κ → ι) (k : κ → ℕ)
    (hab : ∀ i,s (a i) < s (b i)) (hk : ∀ i,2 ≤ k i)
    (ha : ∀ i,k i < j (a i)) (hb : ∀ i,k i < j (b i)) (hinj : Function.Injective k)
    (v : ν → ℚ⟦X⟧) (hv : ∀ m,0 < m → ∀ i,∃ u,First (2*m-1) (v i) u)
    (hi : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (stage s j 1 i))
      (fun i => rationalLift (v i)))) :
    AlgebraicIndependent E (rows s j (choose a b) (index k) v) := by
  have h := pair_prefixes s j hs hj hw a b k hab hk ha hb hinj v hv hi
  refine coordinates_to_rows s j hs hj (choose a b) (index k) (fun i => hk i.1) v ?_
  refine limit_of_prefixes (K:=E) (A:=L) j (index k)
    (fun i => rationalLift (coordinate (s i) (j i)))
    (fun i => rationalLift (extra s (choose a b) (index k) i)) (fun i => rationalLift (v i))
    (fun n i => rationalLift (stage s j n i)) ?_ ?_
  · intro n i hni
    rw [stage,if_pos hni]
  · exact h

/-- Recover the terminal and single extra rows from the odd harmonic
quotients and a family fixed by the half-prime operations. -/
theorem rows_of_reduced (s j : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hj : ∀ i,0 < j i)
    (hw : ∀ i,j i < (s i+1)/2) (a : κ → ι) (k : κ → ℕ)
    (hk : ∀ i,2 ≤ k i) (hkj : ∀ i,k i < j (a i)) (hinj : Function.Injective k)
    (v : ν → ℚ⟦X⟧) (hv : ∀ m,0 < m → ∀ i,First m (v i) 0)
    (hi : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (halfReduced (s i)))
      (fun i => rationalLift (v i)))) :
    AlgebraicIndependent E (rows s j a k v) := by
  exact rows_of_start s j hs hj hw a k hk hkj hinj v
    (fun m hm i => ⟨0,hv _ (by omega) i⟩) (start s j hs hj v (hv 1 (by decide)) hi)

/-- Recover the terminal and paired extra rows from the odd harmonic
quotients and a family fixed by the half-prime operations. -/
theorem pairs_of_reduced (s j : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hj : ∀ i,0 < j i)
    (hw : ∀ i,j i < (s i+1)/2) (a b : κ → ι) (k : κ → ℕ)
    (hab : ∀ i,s (a i) < s (b i)) (hk : ∀ i,2 ≤ k i)
    (ha : ∀ i,k i < j (a i)) (hb : ∀ i,k i < j (b i)) (hinj : Function.Injective k)
    (v : ν → ℚ⟦X⟧) (hv : ∀ m,0 < m → ∀ i,First m (v i) 0)
    (hi : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (halfReduced (s i)))
      (fun i => rationalLift (v i)))) :
    AlgebraicIndependent E (rows s j (choose a b) (index k) v) := by
  exact pairs_of_start s j hs hj hw a b k hab hk ha hb hinj v
    (fun m hm i => ⟨0,hv _ (by omega) i⟩) (start s j hs hj v (hv 1 (by decide)) hi)

end
end BinomialPowerSums.SignedFreedom.Tower
