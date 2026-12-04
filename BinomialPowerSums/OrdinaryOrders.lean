import BinomialPowerSums.OrdinaryDigitCoefficients
import BinomialPowerSums.OrdinaryDigitExpansion
import BinomialPowerSums.ReverseTransfer
import BinomialPowerSums.CompanionOrder

/-! # The least recurrence order of the ordinary binomial power sum

Expanding a recurrence at a row with two base-`p` digits gives a homogeneous
polynomial in each degree below `r`. Independence of the centered binomial
moments forces these polynomials to vanish. In degree `2 * J`, the coefficient
on the second coordinate axis recovers the recurrence on the `J`th companion.
-/

namespace BinomialPowerSums

open Filter Finset Polynomial Companions OrdinaryDigitExpansion

/-- Every eventual rational polynomial recurrence of the ordinary sum
annihilates every admissible companion from the first row onward. -/
theorem ordinary_reverse_transfer {r m : ℕ} (hr : 0 < r) (P : Fin (m + 1) → ℚ[X])
    (hrec : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n : ℚ) * (ordinary r (n + i.val) : ℚ) = 0)
    (J : ℕ) (hJ : 2 * J < r) (b : ℕ) :
    ∑ i, (P i).eval (b : ℚ) * ordinaryCompanion r J (b + i.val) = 0 :=
  reverse_transfer_from_digit_identities hr P b (digitResidual_homogeneous P r b)
    (fun a d ha hd ↦ weighted_digit_residual_zero P hrec a b d ha hd) J hJ

/-- For every positive exponent the ordinary sum has least shift width
`(r + 1) / 2` over `ℂ(n)`. A rational telescoper attains this width. -/
theorem ordinary_least_order (r : ℕ) (hr : 0 < r) :
    HasLeastRecurrenceOrder (fun n ↦ (ordinary r n : ℂ)) ((r + 1) / 2) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  apply_mod_cast CommonBasis.leastOrder_of_transfer (fun n ↦ (ordinary (s + 1) n : ℚ))
    (fun j n ↦ ordinaryCompanion (s + 1) j.val n)
    (ordinary_order_upper_bound hr) (ordinaryCompanion_linearIndependent s _)
  intro m P hrec j
  have hj : 2 * j.val < s + 1 := by have := j.isLt; omega
  exact Eventually.of_forall (ordinary_reverse_transfer hr P hrec j.val hj)

end BinomialPowerSums
