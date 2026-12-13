import BinomialPowerSums.AlternatingIntervals
import BinomialPowerSums.AlternatingShiftedLifting
import BinomialPowerSums.OrdinaryDenominators

/-! # Bounds for the alternating companions before the prime -/

namespace BinomialPowerSums.Companions

open Filter

noncomputable section

private theorem norm_le_den_power {p : ℕ} (hp : p.Prime) (x : ℚ) :
    padicNorm p x ≤ (p:ℚ)^(denExponent p x) := by
  by_cases hx : x=0
  · subst x; simp [denExponent]
  rw [padicNorm.eq_zpow_of_nonzero hx, ← zpow_natCast, denExponent,
    Nat.factorization_def _ hp, padicValRat_def]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)

theorem alternating_all_before (s j : ℕ) {p n : ℕ} (hp : p.Prime) (hn : 2*n < p) :
    padicNorm p (alternatingCompanion (s+1) j n) ≤ 1 := by
  have hd : (alternatingCompanion (s+1) j n).den ∣ Nat.lcmUpto (2*n) ^ (2*j) := by
    apply den_dvd_of_clear
    simpa using alternatingCompanion_integral (s+1) j n
  have he := ord_mono (Rat.den_nz _) (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)) hd p
  apply (norm_le_den_power hp _).trans
  have hu : denExponent p (alternatingCompanion (s+1) j n) = 0 :=
    Nat.eq_zero_of_le_zero (he.trans_eq (by
      simp [Nat.factorization_pow, Nat.factorization_lcmUpto _ hp, Nat.log_of_lt hn]))
  rw [hu, pow_zero]

theorem alternating_all_below (s j : ℕ) (hj : 0 < j) {p n : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hn : n < p) :
    padicNorm p ((p:ℚ)^(2*j-1) * alternatingCompanion (s+1) j n) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpq : 1 ≤ (p:ℚ) := by exact_mod_cast hp.one_lt.le
  have hpow (k : ℕ) : padicNorm p ((p:ℚ)^k) = ((p:ℚ)^k)⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]
  rw [padicNorm.mul, hpow, inv_mul_le_iff₀ (by positivity), mul_one]
  by_cases h : 2*n < p
  · exact (alternating_all_before s j hp h).trans (one_le_pow₀ hpq)
  have he := alternating_upper_interval_den_exponent s hp hp2.ne' hn (le_of_not_gt h) hj
  exact (norm_le_den_power hp _).trans (pow_le_pow_right₀ hpq he)

theorem alternating_one_before (s : ℕ) {p n : ℕ} (hp : p.Prime) (hn : 2*n < p) :
    padicNorm p (alternatingCompanion (s+1) 1 n) ≤ 1 :=
  alternating_all_before s 1 hp hn

theorem alternating_one_below (s : ℕ) {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn : n < p) :
    padicNorm p (p * alternatingCompanion (s+1) 1 n) ≤ 1 := by
  simpa using alternating_all_below s 1 (by decide) hp hp2 hn

theorem alternating_one_prime (s b : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      padicNorm p ((p:ℚ)^2 * alternatingCompanion (s+1) 1 (p+b) -
        alternatingCompanion (s+1) 1 1 * alternating (s+1) b) < 1 :=
  alternatingCompanion_tracks s 1 b

end

end BinomialPowerSums.Companions
