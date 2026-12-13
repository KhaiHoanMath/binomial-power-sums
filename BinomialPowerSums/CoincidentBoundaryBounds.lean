import BinomialPowerSums.CoincidentCentralBounds
import BinomialPowerSums.Basic
import Mathlib.Analysis.PSeries

/-! # Summability at the positive boundary for exponents at least five

An elementary square bound for the largest binomial coefficient gives
a uniform summable bound at the actual point `2⁻ʳ`. No asymptotic formula
for factorials or binomial coefficients is used.
-/

namespace BinomialPowerSums.Coincident.HarmonicRank
open Finset
noncomputable section

theorem central_square_bound (n : ℕ) :
    (n.centralBinom:ℝ)^2*((n:ℝ)+1) ≤ (16:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hrec : ((n:ℝ)+1)*((n+1).centralBinom:ℝ) =
        2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hp : (2*(n:ℝ)+1)^2*((n:ℝ)+2) ≤ 4*((n:ℝ)+1)^3 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (show (0:ℝ) < n+1 by positivity))).mp
    push_cast
    calc
      ((n:ℝ)+1)^2*(((n+1).centralBinom:ℝ)^2*((n:ℝ)+1+1)) =
          (((n:ℝ)+1)*((n+1).centralBinom:ℝ))^2*((n:ℝ)+2) := by ring
      _ = (2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ))^2*((n:ℝ)+2) := by rw [hrec]
      _ = 4*(n.centralBinom:ℝ)^2*((2*(n:ℝ)+1)^2*((n:ℝ)+2)) := by ring
      _ ≤ 4*(n.centralBinom:ℝ)^2*(4*((n:ℝ)+1)^3) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (16*((n:ℝ)+1)^2)*((n.centralBinom:ℝ)^2*((n:ℝ)+1)) := by ring
      _ ≤ (16*((n:ℝ)+1)^2)*(16:ℝ)^n := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((n:ℝ)+1)^2*(16:ℝ)^(n+1) := by rw [pow_succ]; ring

theorem peak_even (n : ℕ) : peak (2*n) = n.centralBinom := by
  simp only [peak,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.centralBinom_eq_two_mul_choose]

theorem peak_succ_le_twice (n : ℕ) : peak (n+1) ≤ 2*peak n := by
  unfold peak
  cases hk : (n+1)/2 with
  | zero =>
    simp only [Nat.choose_zero_right]
    have h := peak_pos n
    unfold peak at h
    omega
  | succ k =>
    rw [Nat.choose_succ_succ]
    have h₁ := choose_le_peak n k
    have h₂ := choose_le_peak n (k+1)
    unfold peak at h₁ h₂
    simp only [Nat.succ_eq_add_one]
    omega

theorem peak_square_bound (n : ℕ) :
    (peak n:ℝ)^2*((n:ℝ)+1) ≤ 2*(4:ℝ)^n := by
  have heven (m : ℕ) : (peak (2*m):ℝ)^2*((2*m:ℕ)+1:ℝ) ≤ 2*(4:ℝ)^(2*m) := by
    rw [peak_even]
    have h := central_square_bound m
    have hp : (4:ℝ)^(2*m)=(16:ℝ)^m := by rw [pow_mul]; norm_num
    rw [hp]
    push_cast
    nlinarith [sq_nonneg (m.centralBinom:ℝ)]
  have hodd (m : ℕ) : (peak (2*m+1):ℝ)^2*((2*m+1:ℕ)+1:ℝ) ≤
      2*(4:ℝ)^(2*m+1) := by
    have hp : (peak (2*m+1):ℝ) ≤ 2*(m.centralBinom:ℝ) := by
      have h := peak_succ_le_twice (2*m)
      rw [peak_even] at h
      exact_mod_cast h
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (peak (2*m+1))) hp 2
    have hc := central_square_bound m
    have he : (4:ℝ)^(2*m+1)=4*(16:ℝ)^m := by
      rw [pow_succ,pow_mul]
      norm_num
      ring
    rw [he]
    push_cast
    calc
      (peak (2*m+1):ℝ)^2*(2*(m:ℝ)+1+1) ≤
          (2*(m.centralBinom:ℝ))^2*(2*(m:ℝ)+1+1) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = 8*((m.centralBinom:ℝ)^2*((m:ℝ)+1)) := by ring
      _ ≤ 2*(4*(16:ℝ)^m) := by nlinarith
  have hn : n=2*(n/2) ∨ n=2*(n/2)+1 := by omega
  rcases hn with h | h
  · simpa only [← h] using heven (n/2)
  · simpa only [← h] using hodd (n/2)

private def probability (n k : ℕ) : ℝ := (n.choose k:ℝ)/(2:ℝ)^n

private theorem probability_mem (n k : ℕ) : 0 ≤ probability n k ∧ probability n k ≤ 1 := by
  refine ⟨by unfold probability; positivity,?_⟩
  apply (div_le_one (by positivity : (0:ℝ) < (2:ℝ)^n)).mpr
  exact_mod_cast Nat.choose_le_two_pow n k

private theorem probability_sum (n : ℕ) : ∑ k ∈ range (n+1),probability n k = 1 := by
  unfold probability
  rw [← sum_div]
  have h : (∑ k ∈ range (n+1),(n.choose k:ℝ))=(2:ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [h,div_self (by positivity : (2:ℝ)^n ≠ 0)]

private theorem probability_peak (n k : ℕ) : probability n k ≤ (peak n:ℝ)/(2:ℝ)^n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast choose_le_peak n k

private theorem boundary_as_sum (r n : ℕ) :
    (ordinary r n:ℝ)/((2:ℝ)^r)^n = ∑ k ∈ range (n+1),(probability n k)^r := by
  have hp : ((2:ℝ)^r)^n=((2:ℝ)^n)^r := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [hp]
  simp only [ordinary,Nat.cast_sum,Nat.cast_pow,sum_div,probability,div_pow]

/-- Uniform summable domination at the positive seed boundary. -/
theorem seed_boundary_bound (r n : ℕ) (hr : 5 ≤ r) :
    (ordinary r n:ℝ)/((2:ℝ)^r)^n ≤ 4/((n:ℝ)+1)^2 := by
  have hmass : (ordinary r n:ℝ)/((2:ℝ)^r)^n ≤ ((peak n:ℝ)/(2:ℝ)^n)^4 := by
    rw [boundary_as_sum]
    calc
      (∑ k ∈ range (n+1),(probability n k)^r) ≤
          ∑ k ∈ range (n+1),((peak n:ℝ)/(2:ℝ)^n)^4*probability n k := by
        apply sum_le_sum
        intro k hk
        calc
          (probability n k)^r ≤ (probability n k)^5 :=
            pow_le_pow_of_le_one (probability_mem n k).1 (probability_mem n k).2 hr
          _ = (probability n k)^4*probability n k := by rw [pow_succ]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (probability_mem n k).1 (probability_peak n k) 4)
            (probability_mem n k).1
      _ = _ := by rw [← mul_sum,probability_sum,mul_one]
  have hpeak : ((peak n:ℝ)/(2:ℝ)^n)^2 ≤ 2/((n:ℝ)+1) := by
    have h := peak_square_bound n
    rw [div_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hp : ((2:ℝ)^n)^2=(4:ℝ)^n := by
      rw [← pow_mul,show n*2=2*n by omega,pow_mul]
      norm_num
    simpa only [hp] using h
  have hsq := pow_le_pow_left₀ (sq_nonneg ((peak n:ℝ)/(2:ℝ)^n)) hpeak 2
  have hbound : ((peak n:ℝ)/(2:ℝ)^n)^4 ≤ 4/((n:ℝ)+1)^2 := by
    simpa only [← pow_mul,div_pow,Nat.mul_assoc,show (2:ℕ)*2=4 by decide,
      show (2:ℝ)^2=4 by norm_num] using hsq
  exact hmass.trans hbound

/-- The actual ordinary seed converges at its positive boundary when
the exponent is at least five. -/
theorem seed_boundary_summable (r : ℕ) (hr : 5 ≤ r) :
    Summable (fun n : ℕ ↦ (ordinary r n:ℝ)/((2:ℝ)^r)^n) := by
  have h : Summable (fun n : ℕ ↦ 1/((n:ℝ)+1)^2) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
        (show Function.Injective (fun n : ℕ ↦ n+1) from fun _ _ h ↦ Nat.add_right_cancel h)
  apply Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ seed_boundary_bound r n hr)
  simpa only [mul_div,mul_one] using h.mul_left 4

/-- A polynomial lower bound at the same actual boundary. -/
theorem seed_boundary_lower (r n : ℕ) :
    1/((n:ℝ)+1)^r ≤ (ordinary r n:ℝ)/((2:ℝ)^r)^n := by
  have hpeak : (2:ℝ)^n ≤ ((n:ℝ)+1)*(peak n:ℝ) := by
    have hs : (2:ℝ)^n = ∑ k ∈ range (n+1),(n.choose k:ℝ) := by
      exact_mod_cast (Nat.sum_range_choose n).symm
    rw [hs]
    calc
      (∑ k ∈ range (n+1),(n.choose k:ℝ)) ≤ ∑ _k ∈ range (n+1),(peak n:ℝ) := by
        apply sum_le_sum
        intro k hk
        exact_mod_cast choose_le_peak n k
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hp : 1/((n:ℝ)+1) ≤ probability n (n/2) := by
    change 1/((n:ℝ)+1) ≤ (peak n:ℝ)/(2:ℝ)^n
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul,mul_comm] using hpeak
  rw [boundary_as_sum]
  calc
    1/((n:ℝ)+1)^r = (1/((n:ℝ)+1))^r := by rw [div_pow,one_pow]
    _ ≤ (probability n (n/2))^r := pow_le_pow_left₀ (by positivity) hp r
    _ ≤ _ := single_le_sum (fun k _ ↦ pow_nonneg (probability_mem n k).1 _)
      (mem_range.mpr (by omega : n/2 < n+1))

/-- A sufficiently large polynomial coefficient weight cannot remain
summable at the boundary. This is only a coefficient-growth statement. -/
theorem weighted_seed_boundary_not_summable (r : ℕ) :
    ¬ Summable (fun n : ℕ ↦ ((n:ℝ)+1)^r*((ordinary r n:ℝ)/((2:ℝ)^r)^n)) := by
  intro h
  have hle (n : ℕ) : (1:ℝ) ≤ ((n:ℝ)+1)^r*((ordinary r n:ℝ)/((2:ℝ)^r)^n) := by
    have h' := (div_le_iff₀ (by positivity : (0:ℝ) < ((n:ℝ)+1)^r)).mp
      (seed_boundary_lower r n)
    simpa only [mul_comm] using h'
  have hc : Summable (fun _n : ℕ ↦ (1:ℝ)) :=
    h.of_nonneg_of_le (fun _ ↦ by positivity) hle
  simp only [summable_const_iff,one_ne_zero] at hc

end
end BinomialPowerSums.Coincident.HarmonicRank
