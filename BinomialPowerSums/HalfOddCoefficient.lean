import BinomialPowerSums.AlternatingSeeds
import BinomialPowerSums.SecondCoefficient

/-! # The degree-two coefficient after eliminating the odd first block -/

namespace BinomialPowerSums.HalfBlocks
open Companions
noncomputable section

theorem half_coefficient_one (s : ℕ) :
    (halfPrimeCoefficient s 1 : ℚ) = ((s:ℚ)+1)*(s-2) := by
  have hchoose : 2 * ((s+2).choose s : ℚ) = (s+1 : ℚ)*(s+2) := by
    have h := Nat.add_one_mul_choose_eq (s+1) 1
    have hs : (s+2).choose s = (s+2).choose 2 := by
      simpa using (Nat.choose_symm (n := s+2) (k := s) (by omega)).symm
    rw [hs]
    have hh : (s+2)*(s+1) = (s+2).choose 2 * 2 := by simpa using h
    exact_mod_cast (by simpa only [Nat.mul_comm] using hh.symm : 2*(s+2).choose 2 = (s+1)*(s+2))
  simp only [halfPrimeCoefficient,one_ne_zero,if_false,mul_one,show s+2-1 = s+1 by omega,
    Nat.choose_succ_self_right]
  push_cast
  linear_combination hchoose

private theorem exponential_gap (r : ℕ) (hr : 4 ≤ r) :
    0 < 4*(2:ℚ)^r - 2*(r:ℚ)^2 - 3*(r:ℚ) - 5 := by
  induction r,hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ,Nat.cast_succ]
    have hr' : (4:ℚ) ≤ r := by exact_mod_cast hr
    nlinarith

theorem odd_residual_eq (s : ℕ) :
    2 * alternatingCompanion (s+1) 1 1 -
      (halfPrimeCoefficient s 1 : ℚ)/2 * (2*((s:ℚ)+1)) =
      ((s:ℚ)+1)/2 * (4*2^(s+1) - 2*((s:ℚ)+1)^2 - 3*((s:ℚ)+1) - 5) := by
  have he := seedNumerator_spec (s+1) 1
  rw [seedNumerator_one] at he
  push_cast at he
  rw [half_coefficient_one]
  linear_combination he / 2

theorem odd_residual_pos (s : ℕ) (hs : 3 ≤ s) :
    0 < 2 * alternatingCompanion (s+1) 1 1 -
      (halfPrimeCoefficient s 1 : ℚ)/2 * (2*((s:ℚ)+1)) := by
  rw [odd_residual_eq]
  apply mul_pos (by positivity)
  simpa only [Nat.cast_add,Nat.cast_one] using exponential_gap (s+1) (by omega)

end
end BinomialPowerSums.HalfBlocks
