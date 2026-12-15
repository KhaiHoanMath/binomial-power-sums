import BinomialPowerSums.SeedRamifiedLaurent

/-! # Constant changes of the ramification parameter

A nonzero constant rescaling of a Laurent parameter preserves the Euler
derivative. In particular rotating the coordinate by `i` converts the
signed cover `z = −x²` into the positive cover `z = t²`.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance rotationDifferential : Differential L := ⟨laurentD⟩
local instance rotationCharZero : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {c : ℂ}

/-- Substitution of `c t` for `t` in both Laurent directions. -/
private def twist (c : ℂ) (a : L) : L where
  coeff n := c^n * a.coeff n
  isPWO_support' := a.isPWO_support.mono
    (by intro n h; exact right_ne_zero_of_mul h)

private theorem support_twist (hc : c ≠ 0) (a : L) :
    (twist c a).support = a.support := by
  ext n
  rw [HahnSeries.mem_support,HahnSeries.mem_support]
  exact mul_ne_zero_iff_left (zpow_ne_zero n hc)

private theorem twist_mul (hc : c ≠ 0) (a b : L) : twist c (a*b) = twist c a * twist c b := by
  ext n
  change c^n * (a*b).coeff n = _
  rw [HahnSeries.coeff_mul,HahnSeries.coeff_mul,Finset.mul_sum]
  refine Finset.sum_congr ?_ ?_
  · ext p
    rw [Finset.mem_antidiagonal,Finset.mem_antidiagonal,support_twist hc,support_twist hc]
  · intro p hp
    have hn := (Finset.mem_antidiagonal.mp hp).2.2
    change c^n * (a.coeff p.1 * b.coeff p.2) =
      c^p.1 * a.coeff p.1 * (c^p.2 * b.coeff p.2)
    rw [← hn,zpow_add₀ hc]
    ring

def rotate (hc : c ≠ 0) : L ≃+* L where
  toFun := twist c
  invFun := twist c⁻¹
  left_inv a := by
    ext n
    change (c⁻¹)^n * (c^n * a.coeff n) = _
    rw [inv_zpow,inv_mul_cancel_left₀ (zpow_ne_zero n hc)]
  right_inv a := by
    ext n
    change c^n * ((c⁻¹)^n * a.coeff n) = _
    rw [inv_zpow,mul_inv_cancel_left₀ (zpow_ne_zero n hc)]
  map_mul' := twist_mul hc
  map_add' a b := by
    ext n
    change c^n * (a+b).coeff n = _
    rw [HahnSeries.coeff_add,mul_add,HahnSeries.coeff_add]
    rfl

theorem rotate_coeff (hc : c ≠ 0) (a : L) (n : ℤ) :
    (rotate hc a).coeff n = c^n * a.coeff n := rfl

theorem rotate_euler (hc : c ≠ 0) (a : L) :
    rotate hc (x * a′) = x * (rotate hc a)′ := by
  ext n
  rw [rotate_coeff,euler_coeff,euler_coeff,rotate_coeff]
  ring

theorem rotate_parameter (hc : c ≠ 0) :
    rotate hc x = algebraMap ℂ L c * x := by
  ext n
  rw [rotate_coeff,constant_mul_coeff,show x = HahnSeries.single 1 1 by exact PowerSeries.coe_X]
  by_cases h : n = 1
  · simp [h]
  · rw [HahnSeries.coeff_single_of_ne h,mul_zero,mul_zero]

theorem rotate_signed : rotate Complex.I_ne_zero (-(x^2)) =
    pull (by decide : 0 < 2) (baseMap z) := by
  rw [map_neg,map_pow,rotate_parameter,mul_pow,← map_pow,Complex.I_sq,map_neg,map_one,
    pull_base_parameter]
  rw [show x = HahnSeries.single 1 1 by exact PowerSeries.coe_X,
    HahnSeries.single_pow,one_pow]
  norm_num
  try ring

end
end BinomialPowerSums.GeometricObstruction.Ramified
