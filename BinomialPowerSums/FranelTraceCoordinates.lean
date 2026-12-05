import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

/-! Integral expansions for the two branches and the weights in the
quadratic transformation of the cubic Franel recurrence. -/

namespace BinomialPowerSums.Franel.Quadratic
open PowerSeries
open scoped PowerSeries
noncomputable section

def linear (k : ℤ) : ℤ⟦X⟧ := 1 + C k * X
def recip (k : ℤ) : ℤ⟦X⟧ := (linear k).invOfUnit 1

@[simp] theorem constant_linear (k : ℤ) : (linear k).constantCoeff = 1 := by simp [linear]
@[simp] theorem constant_recip (k : ℤ) : (recip k).constantCoeff = 1 := by
  simp [recip, constantCoeff_invOfUnit]

@[simp] theorem linear_mul_recip (k : ℤ) : linear k * recip k = 1 := by
  apply mul_invOfUnit
  simp

def a : ℤ⟦X⟧ := X * (linear 2 * recip 4 ^ 2)
def j : ℤ⟦X⟧ := X * (-(linear 4 * recip 2 ^ 2))
def b : ℤ⟦X⟧ := X ^ 2 * (recip 2 * recip 4)
def wa : ℤ⟦X⟧ := linear 2 * recip 4
def wj : ℤ⟦X⟧ := linear 4 * recip 2

@[simp] theorem constant_a : a.constantCoeff = 0 := by simp [a]
@[simp] theorem constant_j : j.constantCoeff = 0 := by simp [j]
@[simp] theorem constant_b : b.constantCoeff = 0 := by simp [b]
@[simp] theorem constant_wa : wa.constantCoeff = 1 := by simp [wa]
@[simp] theorem constant_wj : wj.constantCoeff = 1 := by simp [wj]
@[simp] theorem coeff_one_a : coeff 1 a = 1 := by
  rw [a, show (1:ℕ) = 0+1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  simp
@[simp] theorem coeff_one_j : coeff 1 j = -1 := by
  rw [j, show (1:ℕ) = 0+1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  simp
@[simp] theorem coeff_one_b : coeff 1 b = 0 := by simp [b, coeff_X_pow_mul']

abbrev modTwo := PowerSeries.map (Int.castRingHom (ZMod 2))
private theorem linear_mod_two (k : ℤ) (hk : (k : ZMod 2) = 0) : modTwo (linear k) = 1 := by
  change PowerSeries.map (Int.castRingHom (ZMod 2)) (1 + C k * X) = 1
  rw [map_add, map_one, map_mul, map_C]
  change 1 + C (k : ZMod 2) * _ = 1
  rw [hk, map_zero, zero_mul, add_zero]
private theorem recip_mod_two (k : ℤ) (hk : (k : ZMod 2) = 0) : modTwo (recip k) = 1 := by
  have he := congrArg modTwo (linear_mul_recip k)
  simpa only [map_mul, map_one, linear_mod_two k hk, one_mul] using he

theorem coordinates_mod_two :
    modTwo a = X ∧ modTwo j = X ∧ modTwo b = X ^ 2 ∧
    modTwo wa = 1 ∧ modTwo wj = 1 := by
  have h2 : ((2:ℤ) : ZMod 2) = 0 := by decide
  have h4 : ((4:ℤ) : ZMod 2) = 0 := by decide
  simp only [a,j,b,wa,wj,map_mul,map_pow,map_neg,linear_mod_two _ h2,
    linear_mod_two _ h4,recip_mod_two _ h2,recip_mod_two _ h4,map_X,one_pow,
    mul_one]
  simp only [mul_neg, mul_one, true_and, and_self, and_true]
  ext n
  simp [CharTwo.neg_eq]

end
end BinomialPowerSums.Franel.Quadratic
