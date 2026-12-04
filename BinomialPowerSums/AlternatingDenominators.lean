import BinomialPowerSums.OrdinaryDenominators
import BinomialPowerSums.SeedPositivity
import BinomialPowerSums.HalfPrime

/-! # Prime windows for denominators of alternating companion combinations -/

namespace BinomialPowerSums

open Finset Companions

/-- One integer, independent of the sequence index, clears all the rational
coefficients of the companion combination. -/
theorem alternating_combination_clearing (r J : ℕ) (c : ℕ → ℚ) :
    ∃ B : ℕ, 0 < B ∧ ∀ n,
      (∑ j ∈ range (J+1), c j * alternatingCompanion r j n).den ∣
      B * Nat.lcmUpto (2*n) ^ (2*J) := by
  let B := ∏ j ∈ range (J+1), (c j).den
  refine ⟨B, prod_pos fun j _ ↦ (c j).den_pos, fun n ↦ den_sum_dvd _ _ _ fun j hj ↦ ?_⟩
  have hden : (alternatingCompanion r j n).den ∣ Nat.lcmUpto (2*n) ^ (2*j) := by
    apply den_dvd_of_clear
    simpa using alternatingCompanion_integral r j n
  have hle : j ≤ J := by simpa using hj
  exact (Rat.mul_den_dvd _ _).trans <| Nat.mul_dvd_mul (dvd_prod_of_mem _ hj)
    (hden.trans (pow_dvd_pow _ (by omega)))

theorem alternating_commonDenominator_dvd (r J : ℕ) (c : ℕ → ℚ) :
    ∃ B : ℕ, 0 < B ∧ ∀ N₀ N, commonDenominator
      (fun n ↦ ∑ j ∈ range (J+1), c j * alternatingCompanion r j n) N₀ N ∣
      B * Nat.lcmUpto (2*N) ^ (2*J) := by
  obtain ⟨B,hB,h⟩ := alternating_combination_clearing r J c
  refine ⟨B,hB, fun N₀ N ↦ Finset.lcm_dvd fun n hn ↦ (h n).trans ?_⟩
  have hle := (mem_Icc.mp hn).2
  exact Nat.mul_dvd_mul_left B (pow_dvd_pow_of_dvd (lcmUpto_dvd_of_le (by omega)) _)

/-- The top term dominates every lower term at the prime and the half-prime
index.  The latter input is the valuation extracted from the congruence
modulo `p²`. -/
theorem alternating_combination_prime_windows (s J : ℕ) (hJ : 2*J < s)
    (c : ℕ → ℚ) (hc : c J ≠ 0) :
    ∃ K : ℕ, ∀ p > K, p.Prime →
      let U := fun n ↦ ∑ j ∈ range (J+1), c j * alternatingCompanion (s+1) j n
      p^(2*J) ∣ (U p).den ∧ p^(2*J-1) ∣ (U ((p+1)/2)).den := by
  cases J with
  | zero => simp
  | succ k =>
    obtain ⟨K,hK⟩ := alternatingCompanion_halfPrime_den s (k+1) hJ (Nat.succ_pos k)
    obtain ⟨L,hL⟩ := alternatingCompanion_largePrime_den s (k+1) hJ
    obtain ⟨B,hB,hclear⟩ := alternating_combination_clearing (s+1) k c
    refine ⟨K+L+B+(c (k+1)).den+((c (k+1))⁻¹).den+2, fun p hp pp ↦ ?_⟩
    have hlarge : 2 < p := by omega
    have hlog : p.log (2*p) = 1 :=
      (Nat.log_eq_iff (.inr ⟨pp.one_lt, by omega⟩)).mpr
        ⟨by simp; omega, by simpa [pow_two] using Nat.mul_lt_mul_of_pos_right hlarge pp.pos⟩
    have hB' : ¬p ∣ B := fun hd ↦ (show B<p by omega).not_ge (Nat.le_of_dvd hB hd)
    have hwindow (n t : ℕ) (hn : n ≤ p) (ht : 2*k < t)
        (hT : t ≤ denExponent p (alternatingCompanion (s+1) (k+1) n)) :
        p^t ∣ (∑ j ∈ range (k+1+1), c j * alternatingCompanion (s+1) j n).den := by
      have hlow : (∑ j ∈ range (k+1), c j * alternatingCompanion (s+1) j n).den ∣
          B * Nat.lcmUpto (2*p)^(2*k) :=
        (hclear n).trans (Nat.mul_dvd_mul_left B (pow_dvd_pow_of_dvd
          (lcmUpto_dvd_of_le (by omega)) _))
      have hd := ord_mono (Rat.den_nz _) (mul_ne_zero hB.ne' (pow_ne_zero _ (Nat.lcmUpto_ne_zero _))) hlow p
      have hl : denExponent p (∑ j ∈ range (k+1), c j * alternatingCompanion (s+1) j n) ≤ 2*k := by
        simpa [denExponent, Nat.factorization_mul hB.ne' (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)),
          Nat.factorization_eq_zero_of_not_dvd hB', Nat.factorization_pow, Nat.factorization_lcmUpto _ pp,
          hlog] using hd
      have htop := denExponent_smul_of_unit (p := p) hc (by omega) (by omega)
        (alternatingCompanion (s+1) (k+1) n)
      rw [sum_range_succ]
      apply (pp.pow_dvd_iff_le_factorization (Rat.den_nz _)).mpr
      change t ≤ denExponent p _
      rw [denExponent_add_eq p (by omega), htop]
      exact hT
    exact ⟨hwindow p (2*(k+1)) le_rfl (by omega) <|
      (pp.pow_dvd_iff_le_factorization (Rat.den_nz _)).mp (hL p (by omega) pp),
      hwindow ((p+1)/2) (2*(k+1)-1) (by omega) (by omega) (hK p (by omega) pp).ge⟩

end BinomialPowerSums
