import BinomialPowerSums.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# Common divisors and integral multiples of binomial power sums

The ordinary tail gcd is characterized by its universal property, so the result
applies immediately to rational scalars multiplying the ordinary sum. For the
alternating family, the fixed-divisor primes give an unconditional lower bound.
-/

namespace BinomialPowerSums

open Finset

/-- A prime satisfying the fixed-divisor condition makes the power map the identity. -/
theorem pow_eq_self_of_pred_dvd {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hpr : p - 1 ∣ r - 1) (x : ZMod p) : x ^ r = x := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · simp [hx, hr.ne']
  obtain ⟨a, ha⟩ := hpr
  have he : r = (p - 1) * a + 1 := by omega
  rw [he, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]

/-- Every positive ordinary row has even sum at every positive exponent. -/
theorem two_dvd_ordinary {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    2 ∣ ordinary r n := by
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  calc
    ((ordinary r n : ℕ) : ZMod 2)
        = ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ZMod 2) ^ r := by simp [ordinary]
    _ = ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ZMod 2) := by
      apply sum_congr rfl
      intro k _
      exact pow_eq_self_of_pred_dvd Nat.prime_two hr (by simp) _
    _ = ((2 ^ n : ℕ) : ZMod 2) := by rw [← Nat.cast_sum, Nat.sum_range_choose]
    _ = 0 := by simp [hn.ne', show (2 : ZMod 2) = 0 by decide]

/-- At row `p^a` every interior summand is a multiple of `p^r`. -/
theorem ordinary_primePower_modEq {p : ℕ} (hp : p.Prime) (a r : ℕ) :
    ordinary r (p ^ a) ≡ 2 [MOD p ^ r] := by
  have hpos : 0 < p ^ a := pow_pos hp.pos _
  calc
    ordinary r (p ^ a) ≡ ∑ k ∈ range (p ^ a + 1),
        ((if k = 0 then 1 else 0) + (if k = p ^ a then 1 else 0)) [MOD p ^ r] := by
      apply Nat.ModEq.sum
      intro k hk
      have hlt := mem_range.mp hk
      by_cases hzero : k = 0
      · subst k
        simpa only [Nat.choose_zero_right, one_pow, eq_self, if_true, if_neg (Ne.symm hpos.ne'),
          add_zero] using Nat.ModEq.refl (n := p ^ r) 1
      by_cases hend : k = p ^ a
      · subst k
        simpa only [Nat.choose_self, one_pow, if_neg hzero, eq_self, if_true, zero_add] using
          Nat.ModEq.refl (n := p ^ r) 1
      · simp only [if_neg hzero, if_neg hend, add_zero]
        exact Nat.modEq_zero_iff_dvd.mpr
          (pow_dvd_pow_of_dvd (hp.dvd_choose_pow (by omega) (by omega)) _)
    _ = 2 := by simp [sum_add_distrib]

/-- Prime divisors and the square of two suffice to recognize a divisor of two. -/
theorem dvd_two_of_prime_divisors {d : ℕ}
    (hprime : ∀ {p : ℕ}, p.Prime → p ∣ d → p = 2) (hfour : ¬4 ∣ d) : d ∣ 2 := by
  by_cases he : 2 ∣ d
  · obtain ⟨t, rfl⟩ := he
    by_cases ht : t = 1
    · simp [ht]
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd ht
    have heq := hprime hp (hpt.trans (dvd_mul_left t 2))
    subst p
    obtain ⟨s, rfl⟩ := hpt
    exact (hfour ⟨s, by ring⟩).elim
  · by_contra hd
    have hd1 : d ≠ 1 := by rintro rfl; simp at hd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
    exact he ((hprime hp hpd) ▸ hpd)

/-- The gcd of the ordinary sums on every positive tail equals two.
The equivalence states its universal property for arbitrary natural divisors. -/
theorem ordinary_tail_gcd {r N d : ℕ} (hr : 2 ≤ r) (hN : 0 < N) :
    (∀ n, N ≤ n → d ∣ ordinary r n) ↔ d ∣ 2 := by
  constructor
  · intro h
    apply dvd_two_of_prime_divisors
    · intro p hp hpd
      have hd := h (p ^ N) (Nat.lt_pow_self (n := N) hp.one_lt).le
      have hcong := ordinary_primePower_modEq hp N r
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((hcong.dvd_iff (dvd_pow_self p (by omega))).mp (hpd.trans hd))
    · intro hfour
      have hd := h (2 ^ N) (Nat.lt_pow_self (n := N) (by decide : 1 < 2)).le
      have hpow : 4 ∣ 2 ^ r := by
        obtain ⟨k, hk⟩ : ∃ k, r = 2 + k := ⟨r - 2, by omega⟩
        simp [hk, pow_add]
      have := ((ordinary_primePower_modEq Nat.prime_two N r).dvd_iff hpow).mp
        (hfour.trans hd)
      omega
  · intro hd n hn
    exact hd.trans (two_dvd_ordinary (by omega) (by omega))

/-- A rational scalar times an integer is integral exactly when the reduced
denominator of the scalar divides that integer. -/
theorem integral_mul_iff_den_dvd (c : ℚ) (z : ℤ) :
    (∃ k : ℤ, c * z = k) ↔ (c.den : ℤ) ∣ z := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hz : z = 0
    · simp [hz]
    have hc : c = Rat.divInt k z := by
      rw [Rat.divInt_eq_div, eq_div_iff (Int.cast_ne_zero.mpr hz)]
      exact hk
    rw [hc]
    exact Rat.den_dvd k z
  · rintro ⟨k, hk⟩
    have hc : c * (c.den : ℚ) = c.num :=
      (eq_div_iff (Nat.cast_ne_zero.mpr c.den_nz)).mp (Rat.num_div_den c).symm
    refine ⟨c.num * k, ?_⟩
    rw [hk, Int.cast_mul, Int.cast_mul, Int.cast_natCast, ← mul_assoc, hc]

/-- The integral scalars on the ordinary line are precisely the half-integers. -/
theorem ordinary_integral_multiples {r N : ℕ} (hr : 2 ≤ r) (hN : 0 < N) (c : ℚ) :
    (∀ n, N ≤ n → ∃ z : ℤ, c * (ordinary r n : ℚ) = z) ↔ c.den ∣ 2 := by
  have hcast (k : ℕ) : (∃ z : ℤ, c * (k : ℚ) = z) ↔ c.den ∣ k := by
    simpa only [Int.cast_natCast, Int.natCast_dvd_natCast] using integral_mul_iff_den_dvd c k
  simp_rw [hcast]
  exact ordinary_tail_gcd hr hN

/-- Every prime `p` with `p-1 ∣ r-1` divides every positive alternating row. -/
theorem fixed_divisor_prime_dvd_alternating {p r n : ℕ}
    (hp : p.Prime) (hr : 0 < r) (hpr : p - 1 ∣ r - 1) (hn : 0 < n) :
    (p : ℤ) ∣ alternating r n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have hsum : (∑ k ∈ range (2 * n + 1),
      (-1 : ZMod p) ^ k * (((2 * n).choose k : ℕ) : ZMod p) ^ r) = 0 := by
    simp_rw [pow_eq_self_of_pred_dvd hp hr hpr]
    have h := (add_pow (-1 : ZMod p) 1 (2 * n)).symm
    simpa [show 2 * n ≠ 0 by omega] using h
  simp [alternating, hsum]

end BinomialPowerSums
