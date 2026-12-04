import BinomialPowerSums.AlternatingLattice
import BinomialPowerSums.FixedDivisor
import BinomialPowerSums.Babbage
import BinomialPowerSums.Bernoulli

/-! # The fixed-exponent alternating lattice on an arbitrary tail -/

namespace BinomialPowerSums

open Finset

private theorem odd_tail_dvd_all {p e r N : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (he : e ∣ p^2) (hr : 2 ≤ r)
    (h : ∀ n, N ≤ n → (e : ℤ) ∣ alternating r n) :
    ∀ n, 0 < n → (e : ℤ) ∣ alternating r n := by
  intro n hn
  have hlarge : N ≤ p^N*n := (Nat.lt_pow_self (n := N) hp.one_lt).le.trans
    (Nat.le_mul_of_pos_right _ hn)
  have hm := (ZMod.intCast_eq_intCast_iff _ _ _).mp
    (alternating_prime_power_mul_mod_sq hp hodd hr N n)
  exact ((Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr he) hm).dvd_iff).mp (h _ hlarge)

private theorem cycle_of_odd_common_prime {r p : ℕ} (hr : 2 ≤ r) (hp : p.Prime) (hodd : p ≠ 2)
    (h : ∀ n, 0 < n → (p : ℤ) ∣ alternating r n) : p-1 ∣ r-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hall (x : ZMod p) : x^r = x := by
    simpa only [ZMod.natCast_zmod_val] using
      pow_eq_of_odd_common_divisor (hp.odd_of_ne_two hodd) hr h x.val
  rw [← ZMod.card p]
  apply (FiniteField.forall_pow_eq_one_iff (ZMod p) _).mp
  intro x
  apply Units.ext
  change (x : ZMod p) ^ (r-1) = 1
  apply mul_right_cancel₀ x.ne_zero
  rw [one_mul, ← pow_succ, show r-1+1=r by omega, hall]

/-- The alternating tail has no odd prime-square common divisor. -/
private theorem no_odd_square {r p : ℕ} (hr : 2 ≤ r) (hp : p.Prime) (hodd : p ≠ 2)
    (h : ∀ n, 0 < n → ((p^2 : ℕ) : ℤ) ∣ alternating r n) : False := by
  have hfix := pow_eq_of_odd_common_divisor ((hp.odd_of_ne_two hodd).pow (n := 2)) hr h p
  have hz := (ZMod.natCast_eq_zero_iff (p^r) (p^2)).mpr (pow_dvd_pow p hr)
  rw [Nat.cast_pow, hfix] at hz
  have hsq := (ZMod.natCast_eq_zero_iff p (p^2)).mp hz
  exact (not_le_of_gt (by nlinarith [hp.two_le] : p < p^2)) (Nat.le_of_dvd hp.pos hsq)

/-- The gcd of all alternating values on any positive tail is precisely the
product of the primes satisfying `p−1 ∣ r−1`. -/
theorem alternating_tail_gcd {r N d : ℕ} (hr : 2 ≤ r) (hN : 0 < N) :
    (∀ n, N ≤ n → (d : ℤ) ∣ alternating r n) ↔ d ∣ latticeDenominator r := by
  constructor
  · intro h
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hd
    have htail {e : ℕ} (he : e ∣ d) : ∀ n, N ≤ n → (e : ℤ) ∣ alternating r n :=
      fun n hn ↦ (Int.natCast_dvd_natCast.mpr he).trans (h n hn)
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero =>
        change p ^ 1 ∣ d at hd
        change p ^ 1 ∣ _
        rw [pow_one] at hd ⊢
        apply dvd_prod_of_mem (fun x : ℕ ↦ x)
        apply (mem_latticePrimes_iff hr).mpr
        refine ⟨hp, ?_⟩
        by_cases htwo : p = 2
        · simp [htwo]
        · exact cycle_of_odd_common_prime hr hp htwo
            (odd_tail_dvd_all hp htwo (dvd_pow_self p (by decide)) hr (htail hd))
      | succ k =>
        have hs : p^2 ∣ d := (pow_dvd_pow p (by omega)).trans hd
        exfalso
        by_cases htwo : p = 2
        · subst p
          have h4 := htail hs (2^N) (Nat.lt_pow_self (n := N) (by decide : 1 < 2)).le
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4
          rw [alternating_twoPower_mod_four hr] at hz
          exact (by decide : (2 : ZMod 4) ≠ 0) hz
        · exact no_odd_square hr hp htwo (odd_tail_dvd_all hp htwo dvd_rfl hr (htail hs))
  · intro hd n hn
    exact (Int.natCast_dvd_natCast.mpr hd).trans (latticeDenominator_dvd_alternating hr (by omega))

/-- A rational multiple of the alternating sum is integer-valued on the tail
precisely when its denominator divides the fixed-exponent lattice denominator. -/
theorem alternating_integral_multiples {r N : ℕ} (hr : 2 ≤ r) (hN : 0 < N) (c : ℚ) :
    (∀ n, N ≤ n → ∃ z : ℤ, c * (alternating r n : ℚ) = z) ↔ c.den ∣ latticeDenominator r := by
  simp_rw [integral_mul_iff_den_dvd]
  exact alternating_tail_gcd hr hN

end BinomialPowerSums
