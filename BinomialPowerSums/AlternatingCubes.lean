import BinomialPowerSums.LowOrders

/-!
# The alternating cubes

A polynomial telescoping certificate proves the first-order recurrence for
`T₃`, the sum in Dixon's identity. The certificate is written with integral
coefficients so that checking it reduces to a polynomial identity in two
variables. The summation proof includes both boundary terms.
-/

namespace BinomialPowerSums

open Finset Polynomial

private def signedCube (m k : ℕ) : ℤ := (-1 : ℤ)^k * (m.choose k : ℤ)^3

private theorem signedCube_step (m k : ℕ) (hk : k ≤ m) :
    ((k : ℤ)+1)^3 * signedCube m (k+1) = -((m : ℤ)-k)^3 * signedCube m k := by
  have he := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_succ_right_eq m k)
  push_cast [Nat.cast_sub hk] at he
  unfold signedCube
  rw [pow_succ (-1 : ℤ) k]
  calc
    _ = -((-1 : ℤ)^k) * ((m.choose (k+1) : ℤ) * ((k : ℤ)+1))^3 := by ring
    _ = _ := by rw [he]; ring

private theorem choose_drop (m k : ℕ) :
    (m.choose k : ℤ) * ((m : ℤ)+1) = ((m+1).choose k : ℤ) * ((m : ℤ)+1-k) := by
  by_cases hk : k ≤ m+1
  · have he := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_mul_succ_eq m k)
    push_cast [Nat.cast_sub hk] at he
    exact he
  · simp [Nat.choose_eq_zero_of_lt (show m < k by omega),
      Nat.choose_eq_zero_of_lt (show m+1 < k by omega)]

private theorem signedCube_drop_two (m k : ℕ) :
    (((m : ℤ)+2) * ((m : ℤ)+1))^3 * signedCube m k =
    (((m : ℤ)+2-k) * ((m : ℤ)+1-k))^3 * signedCube (m+2) k := by
  have ha := choose_drop m k
  have hb := choose_drop (m+1) k
  push_cast at hb
  have h : (((m : ℤ)+2)*((m : ℤ)+1)) * (m.choose k : ℤ) =
      (((m : ℤ)+2-k)*((m : ℤ)+1-k)) * ((m+2).choose k : ℤ) := by
    linear_combination ((m : ℤ)+2)*ha + ((m : ℤ)+1-k)*hb
  unfold signedCube
  calc
    _ = (-1 : ℤ)^k * ((((m : ℤ)+2)*((m : ℤ)+1)) * (m.choose k : ℤ))^3 := by ring
    _ = _ := by rw [h]; ring

/-- Twice the quartic certificate, in Horner form in the summation index. -/
private def cubeCertificate (b k : ℤ) : ℤ :=
  ((((9*b-3)*k + (-90*b^2+48*b-6))*k + (348*b^3-252*b^2+54*b-3))*k +
    (-624*b^4+564*b^3-162*b^2+15*b))*k + (448*b^5-480*b^4+168*b^3-20*b^2)

private theorem cubeCertificate_identity (b k : ℤ) :
    (2*b-k)^3 * cubeCertificate b (k+1) + k^3 * cubeCertificate b k =
    2 * (b^2 * (2*b*(2*b-1))^3 + 3*(3*b-2)*(3*b-1)*((2*b-k)*(2*b-1-k))^3) := by
  unfold cubeCertificate
  ring

private def cubeFlux (n k : ℕ) : ℤ :=
  cubeCertificate ((n : ℤ)+1) k * (k : ℤ)^3 * signedCube (2*n+2) k

private def rowFactor (n : ℕ) : ℤ := (2*(n : ℤ)+2)*(2*(n : ℤ)+1)
private def cubeRatio (n : ℕ) : ℤ := 3*(3*(n : ℤ)+1)*(3*(n : ℤ)+2)

private theorem cubeFlux_sub (n k : ℕ) (hk : k ≤ 2*n+2) :
    cubeFlux n k - cubeFlux n (k+1) =
    2 * (rowFactor n)^3 * (((n : ℤ)+1)^2 * signedCube (2*n+2) k +
      cubeRatio n * signedCube (2*n) k) := by
  have hs := signedCube_step (2*n+2) k hk
  have hd := signedCube_drop_two (2*n) k
  have hq := cubeCertificate_identity ((n : ℤ)+1) k
  unfold cubeFlux rowFactor cubeRatio
  push_cast at hs hd ⊢
  linear_combination -cubeCertificate ((n : ℤ)+1) ((k : ℤ)+1) * hs +
    signedCube (2*n+2) k * hq - 2 * (3*(3*(n : ℤ)+1)*(3*(n : ℤ)+2)) * hd

private theorem signedCube_sum_relation (n : ℕ) :
    ((n : ℤ)+1)^2 * (∑ k ∈ range (2*n+2+1), signedCube (2*n+2) k) +
      cubeRatio n * (∑ k ∈ range (2*n+1), signedCube (2*n) k) = 0 := by
  have hz : (∑ k ∈ range (2*n+2+1), (cubeFlux n k - cubeFlux n (k+1))) = 0 := by
    rw [Finset.sum_range_sub']
    simp [cubeFlux, signedCube, Nat.choose_succ_self]
  have ht : (∑ k ∈ range (2*n+2+1), (cubeFlux n k - cubeFlux n (k+1))) =
      ∑ k ∈ range (2*n+2+1), 2*(rowFactor n)^3 *
        (((n : ℤ)+1)^2 * signedCube (2*n+2) k + cubeRatio n * signedCube (2*n) k) :=
    Finset.sum_congr rfl fun k hk => cubeFlux_sub n k (Finset.mem_range_succ_iff.mp hk)
  rw [ht, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hz
  have hshort : (∑ k ∈ range (2*n+2+1), signedCube (2*n) k) =
      ∑ k ∈ range (2*n+1), signedCube (2*n) k := by
    rw [sum_range_succ, sum_range_succ]
    simp [signedCube, Nat.choose_eq_zero_of_lt (show 2*n < 2*n+2 by omega), Nat.choose_succ_self]
  rw [hshort] at hz
  have hf : 2*(rowFactor n)^3 ≠ 0 := by unfold rowFactor; positivity
  exact (mul_eq_zero.mp hz).resolve_left hf

/-- The recurrence of the normalized alternating sum of cubes. -/
theorem alternating_three_step (n : ℕ) :
    ((n : ℤ)+1)^2 * alternating 3 (n+1) =
      3*(3*(n : ℤ)+1)*(3*(n : ℤ)+2) * alternating 3 n := by
  have h := signedCube_sum_relation n
  unfold cubeRatio at h
  unfold alternating
  rw [show 2*(n+1) = 2*n+2 by omega, pow_succ (-1 : ℤ) n]
  change _ * ((-1 : ℤ)^n * (-1) * (∑ k ∈ range (2*n+2+1), signedCube (2*n+2) k)) =
    _ * ((-1 : ℤ)^n * (∑ k ∈ range (2*n+1), signedCube (2*n) k))
  linear_combination -((-1 : ℤ)^n) * h

/-- The normalized alternating sum of cubes is strictly positive. -/
theorem alternating_three_pos (n : ℕ) : 0 < alternating 3 n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := alternating_three_step n
    have hp : 0 < 3*(3*(n : ℤ)+1)*(3*(n : ℤ)+2) * alternating 3 n := by positivity
    rw [← h] at hp
    exact pos_of_mul_pos_right hp (sq_nonneg _)

/-- The alternate minimal-order theorem at exponent three, over any characteristic-zero field. -/
theorem alternating_three_least_order {K : Type*} [Field K] [CharZero K] :
    HasLeastRecurrenceOrder (fun n => (alternating 3 n : K)) 1 := by
  apply leastOrder_one_of_step (a := -3*(3*X+1)*(3*X+2)) (b := (X+1)^2)
  · intro h
    have hz := congrArg (fun p : Polynomial K => p.eval 0) h
    norm_num at hz
  · intro h
    have hz := congrArg (fun p : Polynomial K => p.eval 0) h
    norm_num at hz
  · intro n
    exact_mod_cast (alternating_three_pos n).ne'
  · intro n
    have hs : ((n : K)+1)^2 * (alternating 3 (n+1) : K) =
        3*(3*(n : K)+1)*(3*(n : K)+2) * (alternating 3 n : K) := by
      exact_mod_cast alternating_three_step n
    simp
    <;> linear_combination hs

end BinomialPowerSums
