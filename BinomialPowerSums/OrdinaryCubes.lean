import BinomialPowerSums.Pascal

/-! # Franel's recurrence for the ordinary sum of cubes -/

namespace BinomialPowerSums

open Finset

private abbrev cube (m k : ℕ) : ℤ := (m.choose k : ℤ)^3

private def weight (m : ℤ) : ℤ := 7*m^2 - 7*m + 2

private def certificate (m k : ℤ) : ℤ :=
  (m-1)^2 * (4*k^3 - 6*(3*m-1)*k^2 + 3*m*(9*m-5)*k - 2*m^2*(7*m-5))

private theorem certificate_identity (m k : ℤ) :
    (m-k)^3 * certificate m (k+1) - k^3 * certificate m k =
    m^2*(m*(m-1))^3 - weight m * (m-1)^3 * (m-k)^3 -
    8*(m-1)^2*((m-k)*(m-1-k))^3 := by
  unfold certificate weight
  ring

private def flux (m k : ℕ) : ℤ := certificate m k * (k : ℤ)^3 * cube m k

private theorem flux_sub (n k : ℕ) (hk : k ≤ n+2) :
    flux (n+2) (k+1) - flux (n+2) k = (((n : ℤ)+2)*((n : ℤ)+1))^3 *
      (((n : ℤ)+2)^2 * cube (n+2) k - weight ((n : ℤ)+2) * cube (n+1) k -
        8*((n : ℤ)+1)^2 * cube n k) := by
  have hs := congrArg (fun x : ℤ => x^3) (choose_shift_column (n+2) k hk)
  have hd := congrArg (fun x : ℤ => x^3) (choose_shift_row (n+1) k)
  have ht := congrArg (fun x : ℤ => x^3) (choose_shift_two_rows n k)
  have hq := certificate_identity ((n : ℤ)+2) k
  change _^3 = _^3 at hs hd ht
  unfold flux cube
  push_cast at hs hd ⊢
  linear_combination certificate ((n : ℤ)+2) ((k : ℤ)+1)*hs +
    ((n+2).choose k : ℤ)^3*hq + weight ((n : ℤ)+2)*((n : ℤ)+1)^3*hd +
    8*((n : ℤ)+1)^2*ht

private theorem sum_cube (n : ℕ) : (∑ k ∈ range (n+1), cube n k) = (ordinary 3 n : ℤ) := by
  simp [ordinary, cube]

/-- Franel's classical second-order recurrence, valid from index zero. -/
theorem ordinary_three_step (n : ℕ) :
    ((n : ℤ)+2)^2 * (ordinary 3 (n+2) : ℤ) =
      (7*(n : ℤ)^2+21*n+16) * (ordinary 3 (n+1) : ℤ) +
      8*((n : ℤ)+1)^2 * (ordinary 3 n : ℤ) := by
  have hz : (∑ k ∈ range (n+2+1), (flux (n+2) (k+1) - flux (n+2) k)) = 0 := by
    rw [Finset.sum_range_sub]
    simp [flux, cube, Nat.choose_succ_self]
  have ht : (∑ k ∈ range (n+2+1), (flux (n+2) (k+1) - flux (n+2) k)) =
      ∑ k ∈ range (n+2+1), (((n : ℤ)+2)*((n : ℤ)+1))^3 *
      (((n : ℤ)+2)^2 * cube (n+2) k - weight ((n : ℤ)+2) * cube (n+1) k -
        8*((n : ℤ)+1)^2 * cube n k) :=
    Finset.sum_congr rfl fun k hk => flux_sub n k (Finset.mem_range_succ_iff.mp hk)
  rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hz
  have hmid : (∑ k ∈ range (n+2+1), cube (n+1) k) = (ordinary 3 (n+1) : ℤ) := by
    rw [sum_range_succ, sum_cube]
    simp [cube, Nat.choose_succ_self]
  have hlow : (∑ k ∈ range (n+2+1), cube n k) = (ordinary 3 n : ℤ) := by
    rw [sum_range_succ, sum_range_succ, sum_cube]
    simp [cube, Nat.choose_eq_zero_of_lt (show n < n+2 by omega), Nat.choose_succ_self]
  rw [hmid, hlow, sum_cube] at hz
  have hpos : (((n : ℤ)+2)*((n : ℤ)+1))^3 ≠ 0 := by positivity
  have h := (mul_eq_zero.mp hz).resolve_left hpos
  unfold weight at h
  linear_combination h

end BinomialPowerSums
