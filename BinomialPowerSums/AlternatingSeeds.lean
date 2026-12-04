import BinomialPowerSums.AlternatingPrimePowers

/-! # Alternating seeds at prime indices

The general prime-power congruence specializes to prime indices. A nonzero
integer seed then gives a uniform lower bound for the reduced denominator.
The degree-two seed also admits a simple closed expression.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

/-- The numerator of the alternating companion at an odd prime, with the
canonical clearing multiplier. -/
theorem alternating_prime_numerator (p s j : ℕ) (hp : p.Prime) (ho : p ≠ 2) :
    ∃ z : ℤ, (Nat.lcmUpto (2*p) : ℚ)^(2*j) * alternatingCompanion (s+1) j p = z ∧
      (z : ZMod p) = ((Nat.lcmUpto (2*p)/(2*p) : ℕ) : ZMod p)^(2*j) * (seedNumerator (s+1) j : ZMod p) := by
  simpa only [pow_one] using alternating_primePower_numerator p 1 s j hp ho

/-- A nonzero first-row seed forces the full denominator power at every
sufficiently large prime, with the seed determining the exceptional set. -/
theorem alternating_largePrime_den_of_seed (s j : ℕ) (hseed : seedNumerator (s+1) j ≠ 0) :
    ∃ N, ∀ p ≥ N, p.Prime → p^(2*j) ∣ (alternatingCompanion (s+1) j p).den := by
  refine ⟨(seedNumerator (s+1) j).natAbs + 3, fun p hh hp => ?_⟩
  have hpos : 0 < (seedNumerator (s+1) j).natAbs := Int.natAbs_pos.mpr hseed
  have hs : ¬(p:ℤ) ∣ seedNumerator (s+1) j := by
    rw [Int.ofNat_dvd_left]
    intro hc
    have := Nat.le_of_dvd hpos hc
    omega
  simpa only [pow_one, one_mul] using
    alternatingCompanion_primePower_den p 1 s j hp (by omega) hs

private theorem coeff_two_mul (f g : PowerSeries ℤ) :
    PowerSeries.coeff 2 (f*g) = PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 1 g + PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ]

/-- In degree two, the seed has an elementary closed form. -/
theorem seedNumerator_one (s : ℕ) :
    seedNumerator (s+1) 1 = (s+1 : ℤ) * (4*2^(s+1) - 9*(s+1) - 5) := by
  have hseries (r : ℕ) : -(row (-1) r 2 (fun i => ((2/(i+1) : ℕ) : ℤ))) =
      PowerSeries.C (2^r : ℤ) * (geometric 2 ^ r * geometric (-2) ^ r) -
      (geometric (-2) ^ r * geometric (-1) ^ r) -
      (geometric 2 ^ r * geometric 1 ^ r) := by
    norm_num [row, side, sum_range_succ, prod_range_succ, mul_pow]
    ring
  have hchoose : 2 * ((s+2).choose s : ℤ) = (s+1 : ℤ)*(s+2) := by
    have h := Nat.add_one_mul_choose_eq (s+1) 1
    have hs : (s+2).choose s = (s+2).choose 2 := by
      simpa using (Nat.choose_symm (n := s+2) (k := s) (by omega)).symm
    rw [hs]
    have hh : (s+2)* (s+1) = (s+2).choose 2 * 2 := by simpa using h
    exact_mod_cast (by simpa only [Nat.mul_comm] using hh.symm : 2*(s+2).choose 2 = (s+1)*(s+2))
  simp only [seedNumerator, hseries, mul_one, map_sub, PowerSeries.coeff_C_mul,
    coeff_two_mul, coeff_geometric_pow]
  simp only [Nat.add_zero, Nat.choose_self, Nat.cast_one, pow_zero, one_mul, mul_one,
    pow_one, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one] 
  linear_combination (4*2^(s+1)-5) * hchoose

/-- The degree-two seed is positive throughout the alternating companion range. -/
theorem seedNumerator_one_pos (s : ℕ) (hs : 3 ≤ s) : 0 < seedNumerator (s+1) 1 := by
  rw [seedNumerator_one]
  apply mul_pos (by positivity)
  obtain ⟨k, rfl⟩ : ∃ k, s = k+3 := ⟨s-3, by omega⟩
  have h (k : ℕ) : 9*((k : ℤ)+4)+5 < 4*2^(k+4) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k+1+4 = (k+4)+1 by omega, pow_succ]
      push_cast
      have : 0 < (2:ℤ)^(k+4) := by positivity
      omega
  push_cast
  linarith [h k]


end

end BinomialPowerSums.Companions
