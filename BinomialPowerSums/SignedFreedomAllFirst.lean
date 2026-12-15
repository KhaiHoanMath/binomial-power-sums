import BinomialPowerSums.SignedFreedomAll
import BinomialPowerSums.SignedFreedomSafe
import BinomialPowerSums.SignedFreedomResponse
import BinomialPowerSums.SignedFreedomTowerLog

/-!
# Signed families with unrestricted first rows

The corrected quadratic expression has a double pole at the full prime.
Subtracting the reference at exponent four removes this common pole,
leaving the logarithmic moment difference as derivative. Independent
logarithmic and square-root ratios make this simultaneous for every
exponent, without imposing spacing or a bound on the number of first
companions.
-/

namespace BinomialPowerSums.SignedFreedom

open PowerSeries Companions Coincident HarmonicDigits SignedHarmonicDigits CompanionJets PrimeJet
  SharedPrime Digits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "E" => field seeds
variable {ι κ ν : Type*}

theorem corrected_first (s : ℕ) (hs : 4 ≤ s) :
    FullPrimeBlocks.First (corrected s - corrected 3)
      (C (-2:ℚ) * (logNormalized s - logNormalized 3)) :=
  ⟨corrected_safe hs,corrected_action _ hs⟩

theorem corrected_independent (e : ι → ℕ) (he : ∀ i,3 ≤ e i) (hi : Function.Injective e)
    (s : κ → ℕ) (hs : ∀ i,3 ≤ s i) (hsi : Function.Injective s) :
    AlgebraicIndependent E (Sum.elim (fun i => rationalLift (halfReduced (e i)))
      (fun i => rationalLift (corrected (s i)))) :=
  joint_corrected_from_three e he hi s hs hsi corrected_first (fun n _ => log_normalized_law n)

/-- Any terminal row per exponent, any first row preceding a terminal
row, and two further rows per level above one. -/
theorem signed_repeated_all (e j : ι → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hw : ∀ i,j i < e i/2)
    (q : ν → ι) (hi : Function.Injective q) (hq : ∀ i,1 < j (q i))
    (a b : κ → ι) (k : κ → ℕ) (hab : ∀ i,e (a i) < e (b i))
    (hk : ∀ i,2 ≤ k i) (ha : ∀ i,k i < j (a i)) (hb : ∀ i,k i < j (b i))
    (hki : Function.Injective k) :
    AlgebraicIndependent E
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (Sum.elim (fun z : κ × Bool => series (alternatingCompanion
          (e (Tower.choose a b z)) (Tower.index k z)))
          (fun i => series (alternatingCompanion (e (q i)) 1)))) := by
  have hs (i) : 3 ≤ e i-1 := by have := hj i; have := hw i; omega
  have hsi : Function.Injective (fun i => e i-1) := by
    intro i l h
    apply he
    change e i-1=e l-1 at h
    have := hs i
    have := hs l
    omega
  exact rows_of_corrected e j hj hw q hq a b k hab hk ha hb hki
    (corrected_independent _ hs hsi _ (fun i => hs (q i)) (hsi.comp hi))

end
end BinomialPowerSums.SignedFreedom
