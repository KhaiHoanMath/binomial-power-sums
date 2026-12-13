import BinomialPowerSums.SharedPrimeOddExpansion
import BinomialPowerSums.SharedPrimeAlternatingBounds
import BinomialPowerSums.HalfOdd

/-! # The alternating companion in the two half-prime blocks -/

namespace BinomialPowerSums.HalfBlocks

open Companions PowerSeries Filter
open scoped PowerSeries

noncomputable section

/-- The degree-two alternating deformation series, at exponent `s+1`. -/
def U (s : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (alternatingCompanion (s+1) 1)

private theorem signed_unit {p : ℕ} (hp : p.Prime) :
    padicNorm p ((-1:ℚ)^((p+1)/2)) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rcases neg_one_pow_eq_or ℚ ((p+1)/2) with h|h <;> rw [h] <;> simp

theorem alternating_safe (s : ℕ) : Safe (U s) := by
  filter_upwards [eventually_gt_atTop 2] with p ho hp
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro n hn
    rw [U, coeff_mk]
    exact alternating_one_before s hp (by unfold m at hn; omega)
  · intro n hn
    rw [U, coeff_mk, w, mul_assoc, padicNorm.mul, signed_unit hp, one_mul]
    exact alternating_one_below s hp ho (by unfold m at hn; omega)

theorem alternating_first (s : ℕ) (hs : 1 ≤ s) :
    First (U s) (C ((halfPrimeCoefficient s 1 : ℚ)/2) * (X * H s)) := by
  refine ⟨alternating_safe s, ?_⟩
  intro n
  cases n with
  | zero =>
    filter_upwards [eventually_gt_atTop 2] with p ho hp
    let : Fact p.Prime := ⟨hp⟩
    rw [U, coeff_mk, one_mul, pow_one, add_zero, coeff_C_mul, coeff_zero_eq_constantCoeff,
      map_mul, constantCoeff_X, zero_mul, mul_zero, sub_zero, padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _) (alternating_one_before s hp
      (by unfold m; omega))).trans_lt (w_small hp)
  | succ b =>
    filter_upwards [alternating_one_half s hs b] with p h hp
    let : Fact p.Prime := ⟨hp⟩
    have hp2 := hp.two_le
    rw [U, coeff_mk, one_mul, pow_one, show m p + (b+1) = (p+1)/2+b by unfold m; omega,
      coeff_C_mul, coeff_succ_X_mul, H, coeff_mk, w]
    let ε := (-1:ℚ)^((p+1)/2)
    have he : ε^2 = 1 := by unfold ε; rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    have hh (x y : ℚ) : ε * p * x - y = ε * (p*x - ε*y) := by
      linear_combination y * he
    rw [hh, padicNorm.mul, show padicNorm p ε = 1 from signed_unit hp, one_mul, ← mul_assoc ε]
    exact h hp

theorem alternating_second (s : ℕ) :
    AtBlock 2 (U s) (C (alternatingCompanion (s+1) 1 1) * (X * F s)) := by
  intro n
  cases n with
  | zero =>
    filter_upwards [eventually_gt_atTop 2] with p ho hp
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨q,hq⟩ := hp.odd_of_ne_two ho.ne'
    rw [U, coeff_mk, add_zero, coeff_C_mul, coeff_zero_eq_constantCoeff, map_mul,
      constantCoeff_X, zero_mul, mul_zero, sub_zero, w_sq, sq, mul_assoc, padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _)
      (alternating_one_below s hp ho (by unfold m; omega))).trans_lt (padicNorm.padicNorm_p_lt_one hp.one_lt)
  | succ b =>
    filter_upwards [eventually_gt_atTop 2, alternating_one_prime s b] with p ho h hp
    obtain ⟨q,hq⟩ := hp.odd_of_ne_two ho.ne'
    rw [w_sq, U, coeff_mk, show 2*m p + (b+1) = p+b by unfold m; omega,
      coeff_C_mul, coeff_succ_X_mul, F, coeff_mk]
    exact h hp

/-- The first block is the odd-row harmonic series, and the second block
is the seed series. Both are translated one place. -/
theorem alternating_both (s : ℕ) (hs : 1 ≤ s) :
    Both (U s) (C ((halfPrimeCoefficient s 1 : ℚ)/2) * (X * H s))
      (C (alternatingCompanion (s+1) 1 1) * (X * F s)) :=
  ⟨alternating_first s hs, alternating_second s⟩

end

end BinomialPowerSums.HalfBlocks
