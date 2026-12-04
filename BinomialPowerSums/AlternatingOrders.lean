import BinomialPowerSums.SignedReverseTransfer
import BinomialPowerSums.CompanionOrder

/-! # The least recurrence order of the normalized alternating sum

Signed digit transfer puts every admissible companion in the kernel of each
seed recurrence. The number of independent companions equals the upper
bound supplied by the signed telescoper.
-/

namespace BinomialPowerSums

open Filter Companions

/-- For every exponent `r ≥ 2` the normalized alternating sum has least shift
width `r / 2` over `ℂ(n)`. A rational telescoper attains this width. -/
theorem alternating_least_order {r : ℕ} (hr : 2 ≤ r) :
    HasLeastRecurrenceOrder (fun n ↦ (alternating r n : ℂ)) (r / 2) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  apply_mod_cast CommonBasis.leastOrder_of_transfer (fun n ↦ (alternating (s + 1) n : ℚ))
    (fun j n ↦ alternatingCompanion (s + 1) j.val n)
    (alternating_order_upper_bound hr) (alternatingCompanion_linearIndependent s)
  intro m P hrec j
  have hj : 2 * j.val + 1 < s + 1 := by have := j.isLt; omega
  exact Eventually.of_forall (alternating_reverse_transfer hr P hrec j.val hj)

end BinomialPowerSums
