import BinomialPowerSums.Denominators
import Mathlib.NumberTheory.Bernoulli

/-!
# Bernoulli denominators in the alternating lattice

The von Staudt–Clausen correction is a sum of reciprocals of distinct primes.
Each summand contributes its prime to the reduced denominator. Applied to the
fixed divisors of the alternating rows this proves an integral multiple for
every odd exponent.
-/

namespace BinomialPowerSums

open Finset

/-- The primes in the fixed-divisor product. For `r ≥ 2` the condition
`p-1 ∣ r-1` implies `p ≤ r`. -/
def latticePrimes (r : ℕ) : Finset ℕ :=
  (range (r + 1)).filter fun p => p.Prime ∧ p - 1 ∣ r - 1

/-- The predicted generator denominator for the alternating integer lattice. -/
def latticeDenominator (r : ℕ) : ℕ :=
  ∏ p ∈ latticePrimes r, p

theorem mem_latticePrimes_iff {p r : ℕ} (hr : 2 ≤ r) :
    p ∈ latticePrimes r ↔ p.Prime ∧ p - 1 ∣ r - 1 := by
  simp only [latticePrimes, mem_filter, mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨hp, hd⟩
    have := Nat.le_of_dvd (by omega : 0 < r - 1) hd
    have := hp.two_le
    exact ⟨by omega, hp, hd⟩

private theorem prime_prod_dvd {s : Finset ℕ} {m : ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ∣ m) : (∏ p ∈ s, p) ∣ m := by
  refine s.prod_dvd_of_isRelPrime ?_ hd
  intro p hp q hq hpq
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)

/-- The exact denominator of a sum of reciprocals of distinct primes. -/
theorem den_sum_reciprocal_primes (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, (1 : ℚ) / p).den = ∏ p ∈ s, p := by
  classical
  have hden {t : Finset ℕ} (ht : t ⊆ s) :
      (∑ p ∈ t, (1 : ℚ) / p).den ∣ ∏ p ∈ t, p := by
    have hprod : (∏ p ∈ t, ((1 : ℚ) / p).den) = ∏ p ∈ t, p := by
      apply prod_congr rfl
      intro p hp
      simp [(hs p (ht hp)).ne_zero]
    rw [← hprod]
    exact Finset.Rat.den_sum_dvd_prod_den _ _
  apply Nat.dvd_antisymm (hden (by rfl))
  apply prime_prod_dvd hs
  intro p hp
  let a : ℚ := ∑ q ∈ s, (1 : ℚ) / q
  let b : ℚ := ∑ q ∈ s.erase p, (1 : ℚ) / q
  have hdiff : a - b = (1 : ℚ) / p := by
    have he := s.add_sum_erase (fun q : ℕ => (1 : ℚ) / q) hp
    change (∑ q ∈ s, (1 : ℚ) / q) - (∑ q ∈ s.erase p, (1 : ℚ) / q) = _
    rw [← he, add_sub_cancel_right]
  have h : p ∣ a.den * b.den := by
    have hd := Rat.sub_den_dvd a b
    rw [hdiff, show ((1 : ℚ) / p).den = p by simp [(hs p hp).ne_zero]] at hd
    exact hd
  have hcop : (∏ q ∈ s.erase p, q).Coprime p := by
    refine Nat.Coprime.prod_left ?_
    intro q hq
    exact (Nat.coprime_primes (hs q (mem_erase.mp hq).2) (hs p hp)).mpr (mem_erase.mp hq).1
  have hcop' := Nat.Coprime.of_dvd_left (hden (erase_subset p s)) hcop
  exact ((hs p hp).dvd_mul.mp h).resolve_right ((hs p hp).coprime_iff_not_dvd.mp hcop'.symm)

/-- At odd exponent `2k+1`, the lattice product is the denominator of `B_(2k)`. -/
theorem latticeDenominator_eq_bernoulli_den (k : ℕ) :
    latticeDenominator (2 * k + 1) = (bernoulli (2 * k)).den := by
  let s := latticePrimes (2 * k + 1)
  have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => (mem_filter.mp hp).2.1
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  have hz' : (z : ℚ) = bernoulli (2 * k) + ∑ p ∈ s, (1 : ℚ) / p := by
    simpa [s, latticePrimes, Nat.add_assoc] using hz
  have hb : bernoulli (2 * k) = (z : ℚ) - ∑ p ∈ s, (1 : ℚ) / p := by
    rw [hz', add_sub_cancel_right]
  rw [hb, Rat.intCast_sub_den]
  exact (den_sum_reciprocal_primes s hs).symm

/-- The entire predicted squarefree product divides each positive alternating row. -/
theorem latticeDenominator_dvd_alternating {r n : ℕ} (hr : 2 ≤ r) (hn : 0 < n) :
    (latticeDenominator r : ℤ) ∣ alternating r n := by
  apply Int.natCast_dvd.mpr
  apply prime_prod_dvd
  · intro p hp
    exact ((mem_latticePrimes_iff hr).mp hp).1
  · intro p hp
    obtain ⟨hp', hd⟩ := (mem_latticePrimes_iff hr).mp hp
    exact Int.natCast_dvd.mp (fixed_divisor_prime_dvd_alternating hp' (by omega) hd hn)

/-- Multiplication by the reciprocal of the Bernoulli denominator gives
an integer at every positive row for each odd exponent at least three. -/
theorem bernoulli_den_dvd_alternating {n k : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ((bernoulli (2 * k)).den : ℤ) ∣ alternating (2 * k + 1) n := by
  rw [← latticeDenominator_eq_bernoulli_den]
  exact latticeDenominator_dvd_alternating (by omega) hn

end BinomialPowerSums
