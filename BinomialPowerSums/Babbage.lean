import BinomialPowerSums.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Prime scaling of alternating sums modulo a prime square

Vandermonde's convolution for rows `p` and `pn` proves Babbage's congruence.
Its interior terms have one factor of `p` from each row. This gives congruences
on arbitrarily late tails for the normalized alternating sums.
-/

namespace BinomialPowerSums

open Finset

/-- In a row divisible by `p`, an index not divisible by `p` contributes a
binomial coefficient divisible by `p`. -/
theorem dvd_choose_mul_of_not_dvd {p : ℕ} (hp : p.Prime) (n k : ℕ) (hk : ¬p ∣ k) :
    p ∣ (p * n).choose k := by
  let : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p*n) (k := k) (p := p)
  have hpos : 0 < k % p := Nat.pos_of_ne_zero (fun hz => hk (Nat.dvd_of_mod_eq_zero hz))
  apply Nat.modEq_zero_iff_dvd.mp
  simpa [Nat.choose_eq_zero_of_lt hpos] using h

/-- Babbage's binomial congruence, valid also for `p = 2`. -/
theorem choose_prime_mul_mod_sq {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    (p*n).choose (p*k) ≡ n.choose k [MOD p^2] := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [Nat.ModEq]
    | succ k =>
      have hpos : 0 < p * (k + 1) := Nat.mul_pos hp.pos (by omega)
      simp [Nat.choose_eq_zero_of_lt hpos, Nat.ModEq]
  | succ n ih =>
    cases k with
    | zero => simp [Nat.ModEq]
    | succ k =>
      let K := p * (k+1)
      have hpK : p ≤ K := by dsimp [K]; rw [Nat.mul_succ]; omega
      have hKp : K - p = p*k := by dsimp [K]; rw [Nat.mul_succ]; omega
      have hK : p ∣ K := dvd_mul_right p (k+1)
      change (p*(n+1)).choose K ≡ (n+1).choose (k+1) [MOD p^2]
      rw [Nat.mul_succ, Nat.add_comm (p*n) p, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.choose_succ_succ']
      calc
        _ ≡ ∑ i ∈ range (K+1), ((if i = p then n.choose k else 0) +
              (if i = 0 then n.choose (k+1) else 0)) [MOD p^2] := by
          apply Nat.ModEq.sum
          intro i hi
          have hiK : i ≤ K := mem_range_succ_iff.mp hi
          by_cases h0 : i = 0
          · subst i
            simpa [hp.ne_zero, Ne.symm hp.ne_zero, K] using ih (k+1)
          by_cases he : i = p
          · subst i
            simpa [hp.ne_zero, hKp] using ih k
          by_cases hlt : p < i
          · simp [Nat.choose_eq_zero_of_lt hlt, he, h0, Nat.ModEq]
          · have hpi : ¬p ∣ i := fun h => (by omega : ¬p ≤ i) (Nat.le_of_dvd (by omega) h)
            have hnpi : ¬p ∣ K - i := fun h => hpi ((Nat.dvd_sub_iff_right hiK hK).mp h)
            have hleft := hp.dvd_choose_self h0 (by omega)
            have hright := dvd_choose_mul_of_not_dvd hp n (K-i) hnpi
            simp only [if_neg he, if_neg h0, zero_add]
            exact Nat.modEq_zero_iff_dvd.mpr (by simpa [sq] using Nat.mul_dvd_mul hleft hright)
        _ = n.choose k + n.choose (k+1) := by simp [sum_add_distrib, hpK]

/-- An odd prime step preserves the normalized alternating sum modulo `p²`. -/
theorem alternating_prime_mul_mod_sq {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : 2 ≤ r) (n : ℕ) :
    ((alternating r (p*n) : ℤ) : ZMod (p^2)) = ((alternating r n : ℤ) : ZMod (p^2)) := by
  let S := range (2 * n + 1)
  let T := range (2 * (p*n) + 1)
  let f (k : ℕ) := (-1 : ZMod (p^2)) ^ k * (((2*(p*n)).choose k : ℕ) : ZMod (p^2)) ^ r
  have hrow : 2 * (p*n) = p * (2*n) := by ring
  have hsub : S.image (p*·) ⊆ T := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    have hle := Nat.mul_le_mul_left p (mem_range_succ_iff.mp hk)
    exact mem_range_succ_iff.mpr (hrow ▸ hle)
  have hsum : ∑ k ∈ T, f k = ∑ k ∈ S.image (p*·), f k := by
    symm
    apply sum_subset hsub
    intro k hk hnot
    have hnk : ¬p ∣ k := by
      rintro ⟨t, rfl⟩
      apply hnot
      apply mem_image.mpr
      refine ⟨t, ?_, rfl⟩
      have hle := mem_range_succ_iff.mp hk
      rw [hrow] at hle
      exact mem_range_succ_iff.mpr (Nat.le_of_mul_le_mul_left hle hp.pos)
    have hpc : p ∣ (2*(p*n)).choose k := by rw [hrow]; exact dvd_choose_mul_of_not_dvd hp _ _ hnk
    have hpow := (pow_dvd_pow_of_dvd hpc r)
    have hd : p^2 ∣ ((2*(p*n)).choose k)^r := (pow_dvd_pow p hr).trans hpow
    have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_pow] at hc
    simp [f, hc]
  rw [sum_image (by intro i hi j hj hij; exact Nat.eq_of_mul_eq_mul_left hp.pos hij)] at hsum
  have hsign (k : ℕ) : (-1 : ZMod (p^2)) ^ (p*k) = (-1)^k := by
    rw [pow_mul, (hp.odd_of_ne_two hp2).neg_one_pow]
  have hterm (i : ℕ) : f (p*i) = (-1 : ZMod (p^2))^i *
      (((2*n).choose i : ℕ) : ZMod (p^2))^r := by
    dsimp [f]
    rw [hrow, hsign, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (choose_prime_mul_mod_sq hp (2*n) i)]
  simp_rw [hterm] at hsum
  simp only [alternating, Int.cast_mul, Int.cast_pow, Int.cast_sum, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, hsign]
  exact congrArg (fun x => (-1 : ZMod (p^2))^n * x) hsum

/-- Iteration supplies witnesses at arbitrarily late powers of an odd prime. -/
theorem alternating_prime_power_mul_mod_sq {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : 2 ≤ r) (a n : ℕ) :
    ((alternating r (p^a*n) : ℤ) : ZMod (p^2)) = ((alternating r n : ℤ) : ZMod (p^2)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ' p a, mul_assoc, alternating_prime_mul_mod_sq hp hp2 hr, ih]

end BinomialPowerSums
