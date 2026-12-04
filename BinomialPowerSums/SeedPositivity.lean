import BinomialPowerSums.AlternatingSeeds
import BinomialPowerSums.SeedDiagonal
import BinomialPowerSums.SeedGrowth
import Mathlib.RingTheory.PowerSeries.Expand

/-! # Positivity and denominator witnesses for all alternating companions

The two endpoint terms are equal in even degree. Their common coefficient
is a positive binomial sum. The quadratic substitution proves its value at
the borderline exponent, and the comparison of successive exponents gives
the strict inequality throughout the companion range.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries SeedGrowth

noncomputable section

theorem endpoint_coeff (s j : ℕ) :
    coeff (2*j) (geometric (2:ℤ)^(s+1) * geometric (1:ℤ)^(s+1)) =
      (seedSum s j : ℤ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold seedSum
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  simp only [coeff_geometric_pow, one_pow, one_mul]
  rw [Nat.choose_symm_of_eq_add (a := s) (b := k) rfl,
    Nat.choose_symm_of_eq_add (a := s) (b := 2*j-k) rfl]

theorem seedSum_diagonal (j : ℕ) :
    seedSum (2*j) j = 2^(2*j+2*j) * (2*j+j).choose j := by
  have h := endpoint_diagonal j
  rw [endpoint_coeff] at h
  have hpow : (4:ℤ)^(2*j) = 2^(2*j+2*j) := by
    rw [show (4:ℤ)=2*2 by norm_num, mul_pow, pow_add]
  rw [hpow, show 3*j=2*j+j by omega] at h
  exact_mod_cast h

private theorem center_expansion :
    geometric (2:ℤ) * geometric (-2:ℤ) =
      PowerSeries.expand 2 (by decide) (geometric (4:ℤ)) := by
  let a := geometric (2:ℤ) * geometric (-2:ℤ)
  let b := PowerSeries.expand 2 (by decide) (geometric (4:ℤ))
  let c : PowerSeries ℤ := 1 - 4*X^2
  have ha : a*c = 1 := by
    have hp : geometric (2:ℤ) * (1-2*X) = 1 := by simpa using geometric_mul_one_sub (2:ℤ)
    have hn : geometric (-2:ℤ) * (1+2*X) = 1 := by simpa using geometric_mul_one_sub (-2:ℤ)
    calc
      _ = (geometric (2:ℤ) * (1-2*X)) * (geometric (-2:ℤ) * (1+2*X)) := by unfold a c; ring
      _ = _ := by rw [hp, hn, mul_one]
  have hb : b*c = 1 := by
    have h := congrArg (PowerSeries.expand (R := ℤ) 2 (by decide)) (geometric_mul_one_sub (4:ℤ))
    have hfour : (PowerSeries.expand (R := ℤ) 2 (by decide)) 4 = 4 := map_ofNat _ _
    simpa [b, c, PowerSeries.expand_C, hfour] using h
  change a = b
  calc
    _ = a*(b*c) := by rw [hb, mul_one]
    _ = b*(a*c) := by ring
    _ = _ := by rw [ha, mul_one]

/-- Explicit integer form of the first alternating row in degree `2*j`. -/
theorem seedNumerator_eq (s j : ℕ) :
    seedNumerator (s+1) j =
      2^(s+1) * 4^j * ((s+j).choose j : ℤ) - 2*(seedSum s j : ℤ) := by
  let E := geometric (2:ℤ)^(s+1) * geometric (1:ℤ)^(s+1)
  have hminus : coeff (2*j) (geometric (-2:ℤ)^(s+1) * geometric (-1:ℤ)^(s+1)) =
      coeff (2*j) E := by
    have he : rescale (-1:ℤ) E = geometric (-2:ℤ)^(s+1) * geometric (-1:ℤ)^(s+1) := by
      simp [E, rescale_geometric]
    rw [← he, coeff_rescale, pow_mul]
    norm_num
  have hc : coeff (2*j) ((geometric (2:ℤ) * geometric (-2:ℤ))^(s+1)) =
      (4:ℤ)^j * ((s+j).choose j : ℤ) := by
    rw [center_expansion, ← map_pow, coeff_expand_mul, coeff_geometric_pow, Nat.choose_symm_add]
  have hseries (r : ℕ) : -(row (-1) r 2 (fun i => ((2/(i+1) : ℕ) : ℤ))) =
      C (2^r : ℤ) * ((geometric 2 * geometric (-2))^r) -
      (geometric (-2) ^ r * geometric (-1) ^ r) -
      (geometric 2 ^ r * geometric 1 ^ r) := by
    norm_num [row, side, sum_range_succ, prod_range_succ, mul_pow]
    ring
  simp only [seedNumerator, hseries, map_sub, coeff_C_mul, hc, hminus, E, endpoint_coeff]
  ring

/-- Integer seed positivity whenever `2*j < r-1`, as in the manuscript. -/
theorem seedNumerator_pos (s j : ℕ) (hj : 2*j < s) : 0 < seedNumerator (s+1) j := by
  have hlt := seedSum_lt_of_base hj (by
    simpa only [show 2*j+2*j = 4*j by omega, show 2*j+j = 3*j by omega] using
      (seedSum_diagonal j).le)
  have h : (seedSum s j : ℤ) < (2:ℤ)^(s+2*j) * ((s+j).choose j : ℤ) := by exact_mod_cast hlt
  have hh : (2:ℤ)^(s+1) * 4^j = 2 * 2^(s+2*j) := by
    rw [pow_succ, pow_add, pow_mul]
    norm_num
    ring
  rw [seedNumerator_eq, hh]
  linarith

/-- Positivity of the actual rational first-row companion, in all indices
strictly below the exceptional odd endpoint. -/
theorem alternatingCompanion_seed_pos (s j : ℕ) (hj : 2*j < s) :
    0 < alternatingCompanion (s+1) j 1 := by
  have h := seedNumerator_spec (s+1) j
  have hz : (0:ℚ) < (seedNumerator (s+1) j : ℚ) := by exact_mod_cast seedNumerator_pos s j hj
  by_contra! hh
  linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (2:ℚ)^(2*j)) hh]

/-- Unconditional prime denominator lower bound for every alternating
companion in the range `2*j < r-1`. -/
theorem alternatingCompanion_largePrime_den (s j : ℕ) (hj : 2*j < s) :
    ∃ N, ∀ p ≥ N, p.Prime → p^(2*j) ∣ (alternatingCompanion (s+1) j p).den :=
  alternating_largePrime_den_of_seed s j (seedNumerator_pos s j hj).ne'

end

end BinomialPowerSums.Companions
