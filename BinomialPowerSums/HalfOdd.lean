import BinomialPowerSums.SharedPrimeOddShift
import BinomialPowerSums.HalfBlocks

/-! # The first odd half-prime block and its separation

The alternating seed occurs in the first scaled block of the odd
deformation. Two odd deformations, divided by their respective seeds,
are not constant multiples. The obstruction is already visible in
their constant and linear coefficients.
-/

namespace BinomialPowerSums.HalfBlocks
open PowerSeries Filter Finset Companions PrimeJet.SharedPrime
open scoped PowerSeries
noncomputable section

def H (s : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (oddCompanion (s+1))
def F (s : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (fun n ↦ (alternating (s+1) n : ℚ))

private theorem sign_norm (p : ℕ) (hp : p.Prime) :
    padicNorm p ((-1:ℚ)^((p+1)/2)) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rcases neg_one_pow_eq_or ℚ ((p+1)/2) with h|h <;> rw [h] <;> simp

theorem odd_first (s : ℕ) : First (H s) (PowerSeries.C (2*((s:ℚ)+1)) * F s) := by
  constructor
  · filter_upwards [eventually_gt_atTop 3] with p ho hp
    let : Fact p.Prime := ⟨hp⟩
    constructor
    · intro n hn
      rw [H,coeff_mk]
      exact odd_before s p n hp hn
    · intro n hn
      rw [H,coeff_mk,w,mul_assoc,padicNorm.mul]
      have hl : n < 2*p := by unfold m at hn; omega
      have hε : padicNorm p ((-1:ℚ)^((p+1)/2)) = 1 := sign_norm p hp
      rw [hε,one_mul]
      exact odd_middle s p n hp ho hl
  · intro n
    filter_upwards [odd_shift s n] with p h hp
    let : Fact p.Prime := ⟨hp⟩
    have hid : ((-1:ℚ)^((p+1)/2))^2 = 1 := by rw [← pow_mul,mul_comm _ 2,pow_mul]; norm_num
    rw [one_mul,pow_one,H,coeff_mk,coeff_C_mul,F,coeff_mk,w,m]
    let ε := (-1:ℚ)^((p+1)/2)
    have hu : padicNorm p ε = 1 := sign_norm p hp
    have hm := h hp
    rw [← one_mul (padicNorm _ _),← hu,← padicNorm.mul,hu] at hm
    apply lt_of_eq_of_lt _ hm
    congr 1
    dsimp [ε]
    linear_combination (2*((s:ℚ)+1)*(alternating (s+1) n:ℚ)) * hid

private theorem odd_value (s n : ℕ) :
    oddCompanion (s+1) n = (-1:ℚ)^n *
      ∑ k ∈ range (2*n+1+1), (-1:ℚ)^k * ((2*n+1).choose k:ℚ)^(s+1) *
        coeff 1 ((side reciprocalWeight k *
          side (fun i ↦ -reciprocalWeight i) (2*n+1-k))^(s+1)) := by
  rw [oddCompanion,row,map_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  have he (a : ℤ) : (a:ℚ⟦X⟧) = PowerSeries.C (a:ℚ) := by simp
  rw [he,coeff_C_mul]
  push_cast
  rfl

theorem H_zero (s : ℕ) : constantCoeff (H s) = -2*((s:ℚ)+1) := by
  norm_num [H,odd_value,sum_range_succ,side,prod_range_succ,reciprocalWeight,
    coeff_one_pow,coeff_one_mul]
  ring

theorem H_one (s : ℕ) : coeff 1 (H s) = ((s:ℚ)+1)*(11/3-3^(s+1)) := by
  norm_num [H,odd_value,sum_range_succ,side,prod_range_succ,reciprocalWeight,
    coeff_one_pow,coeff_one_mul,Nat.choose]
  ring

theorem F_zero (s : ℕ) : constantCoeff (F s) = 1 := by simp [F]

theorem F_one (s : ℕ) : coeff 1 (F s) = 2^(s+1)-2 := by
  norm_num [F,alternating,Nat.choose,sum_range_succ]
  ring

private theorem gap_strict :
    StrictMono (fun s : ℕ ↦ (3:ℚ)^(s+1) - 2*2^(s+1)) := by
  apply strictMono_nat_of_lt_succ
  intro s
  have h : (2:ℚ)^(s+1) < 3^(s+1) := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  rw [pow_succ 3 (s+1),pow_succ 2 (s+1)]
  linarith

/-- Comparison of the first two coefficients distinguishes the normalized odd series. -/
theorem odd_not_proportional {s t : ℕ} (hs : 3 ≤ s) (hst : s < t) {a b : ℚ} (ha : a ≠ 0) :
    PowerSeries.C a * H s * F t ≠ PowerSeries.C b * H t * F s := by
  intro he
  have h0 := congrArg constantCoeff he
  have h1 := congrArg (coeff 1) he
  simp only [map_mul,constantCoeff_C,H_zero,F_zero,mul_one] at h0
  rw [coeff_one_mul,coeff_C_mul,coeff_one_mul,coeff_C_mul] at h1
  simp only [map_mul,constantCoeff_C,H_zero,F_zero,H_one,F_one] at h1
  have heq : a*((s:ℚ)+1) = b*((t:ℚ)+1) := by linarith
  have hpos : (0:ℚ) < (s:ℚ)+1 := by
    have : (3:ℚ) ≤ s := by exact_mod_cast hs
    linarith
  apply (gap_strict hst).ne
  apply mul_left_cancel₀ (mul_ne_zero ha hpos.ne')
  linear_combination -h1 + (11/3 - (3:ℚ)^(t+1) - 2*(2^(s+1)-2)) * heq

end
end BinomialPowerSums.HalfBlocks
