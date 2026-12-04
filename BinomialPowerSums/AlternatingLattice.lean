import BinomialPowerSums.Denominators

/-!
# The integer lattice on the alternating line for even exponents

For odd primes we use row `p^a - 1`. Its signed binomial coefficients are
all one modulo `p`, and after an even power the remaining signs sum to one.
Powers of two supply separate witnesses against divisibility by four.
-/

namespace BinomialPowerSums

open Finset

/-- The coefficients in row `p^a - 1` are the alternating signs modulo `p`. -/
theorem choose_primePower_sub_one {p : ℕ} (hp : p.Prime) (a k : ℕ) (hk : k < p ^ a) :
    (((p ^ a - 1).choose k : ℕ) : ZMod p) = (-1) ^ k := by
  have hpos : 0 < p ^ a := pow_pos hp.pos _
  induction k with
  | zero => simp
  | succ k ih =>
    have hzero := (ZMod.natCast_eq_zero_iff ((p ^ a).choose (k + 1)) p).mpr
      (hp.dvd_choose_pow (by omega) (by omega))
    have hpascal : (p ^ a).choose (k + 1) =
        (p ^ a - 1).choose k + (p ^ a - 1).choose (k + 1) := by
      simpa [Nat.sub_add_cancel hpos] using Nat.choose_succ_succ' (p ^ a - 1) k
    rw [hpascal, Nat.cast_add, ih (by omega)] at hzero
    rw [pow_succ]
    linear_combination hzero

/-- An alternating sum of signs with an odd number of terms equals one. -/
theorem sum_sign_even {R : Type*} [CommRing R] (n : ℕ) :
    (∑ k ∈ range (2 * n + 1), (-1 : R) ^ k) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, ih, pow_succ (-1 : R) (2 * n + 1)]
    ring

/-- Normalized alternating residues at the special rows immediately below odd
prime powers. This congruence applies also to exponent zero. -/
theorem alternating_even_special_row {p r n a : ℕ} (hp : p.Prime)
    (hr : Even r) (hrow : p ^ a = 2 * n + 1) :
    ((alternating r n : ℤ) : ZMod p) = (-1) ^ n := by
  have hsum : (∑ k ∈ range (2 * n + 1),
      (-1 : ZMod p) ^ k * (((2 * n).choose k : ℕ) : ZMod p) ^ r) = 1 := by
    trans (∑ k ∈ range (2 * n + 1), (-1 : ZMod p) ^ k)
    rotate_left
    · exact sum_sign_even n
    apply sum_congr rfl
    intro k hk
    have hchoose := choose_primePower_sub_one hp a k (by rw [hrow]; exact mem_range.mp hk)
    rw [hrow, Nat.add_sub_cancel] at hchoose
    rw [hchoose, ← pow_mul, Nat.mul_comm k r, pow_mul, hr.neg_one_pow, one_pow, mul_one]
  simp [alternating, hsum]

private theorem sign_mul_two_mod_four (n : ℕ) : (-1 : ZMod 4) ^ n * 2 = 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, show (-1 : ZMod 4) * 2 = 2 by decide, ih]

/-- For every exponent at least two the alternating sums at powers of two are
congruent to two modulo four. -/
theorem alternating_twoPower_mod_four {r : ℕ} (hr : 2 ≤ r) (a : ℕ) :
    ((alternating r (2 ^ a) : ℤ) : ZMod 4) = 2 := by
  let n := 2 ^ a
  have hn : 0 < n := pow_pos (by decide) _
  have he : 2 * n = 2 ^ (a + 1) := by simp [n, pow_succ, Nat.mul_comm]
  have hpow : 4 ∣ 2 ^ r := by
    obtain ⟨k, hk⟩ : ∃ k, r = 2 + k := ⟨r - 2, by omega⟩
    simp [hk, pow_add]
  have hsum : (∑ k ∈ range (2 * n + 1),
      (-1 : ZMod 4)^k * (((2 * n).choose k : ℕ) : ZMod 4)^r) = 2 := by
    calc
      _ = ∑ k ∈ range (2 * n + 1),
          ((if k = 0 then 1 else 0) + (if k = 2 * n then 1 else 0) : ZMod 4) := by
        apply sum_congr rfl
        intro k hk
        by_cases hz : k = 0
        · subst k
          simp [show 0 ≠ 2 * n by omega]
        by_cases hs : k = 2 * n
        · subst k
          simp [show 2 * n ≠ 0 by omega, pow_mul]
        · have hc : 2 ∣ (2 * n).choose k := by
            rw [he]
            exact Nat.prime_two.dvd_choose_pow hz (he ▸ hs)
          have hd := (ZMod.natCast_eq_zero_iff (((2 * n).choose k)^r) 4).mpr
            (hpow.trans (pow_dvd_pow_of_dvd hc r))
          rw [Nat.cast_pow] at hd
          simp [hz, hs, hd]
      _ = 2 := by simp [sum_add_distrib, show (1 : ZMod 4) + 1 = 2 by decide]
  change ((alternating r n : ℤ) : ZMod 4) = 2
  simpa [alternating, hsum] using sign_mul_two_mod_four n

/-- For every positive tail, the common divisors of the alternating sums at an
even exponent at least two are precisely the divisors of two. -/
theorem alternating_even_tail_gcd {r N d : ℕ} (hr : 2 ≤ r) (heven : Even r)
    (hN : 0 < N) : (∀ n, N ≤ n → (d : ℤ) ∣ alternating r n) ↔ d ∣ 2 := by
  constructor
  · intro h
    apply dvd_two_of_prime_divisors
    · intro p hp hpd
      by_contra hp2
      obtain ⟨n, hn⟩ : Odd (p ^ (2*N+1)) := (hp.odd_of_ne_two hp2).pow
      have hlarge := Nat.lt_pow_self (n := 2*N+1) hp.one_lt
      have hnN : N ≤ n := by omega
      have hd := (Int.natCast_dvd_natCast.mpr hpd).trans (h n hnN)
      have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
      rw [alternating_even_special_row hp heven hn] at hzero
      let : Fact p.Prime := ⟨hp⟩
      exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hzero
    · intro hfour
      have hlarge := (Nat.lt_pow_self (n := N) (by decide : 1 < 2)).le
      have hd : (4 : ℤ) ∣ alternating r (2^N) :=
        (Int.natCast_dvd_natCast.mpr hfour).trans (h (2^N) hlarge)
      have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
      rw [alternating_twoPower_mod_four hr] at hzero
      exact (by decide : (2 : ZMod 4) ≠ 0) hzero
  · intro hd n hn
    exact (Int.natCast_dvd_natCast.mpr hd).trans
      (fixed_divisor_prime_dvd_alternating Nat.prime_two (by omega) (by simp) (by omega))

/-- The integral scalars on the alternating line are precisely the half-integers
whenever the exponent is even and at least two. -/
theorem alternating_even_integral_multiples {r N : ℕ} (hr : 2 ≤ r) (heven : Even r)
    (hN : 0 < N) (c : ℚ) :
    (∀ n, N ≤ n → ∃ z : ℤ, c * (alternating r n : ℚ) = z) ↔ c.den ∣ 2 := by
  simp_rw [integral_mul_iff_den_dvd]
  exact alternating_even_tail_gcd hr heven hN

end BinomialPowerSums
