import BinomialPowerSums.OrdinaryCompleteGradient

/-!
# Three exponents with the same two positive indices

Use amplitudes to normalize both rows to start with X. For the second
rows, subtract the first exponent's normalized row. This gives two
prime directions. The weight direction, projected away from the three
separate Euler directions, gives the third direction on the upper rows.
Its second coefficient depends only on the lower row.
-/

namespace BinomialPowerSums.Coincident.DigitTangent.Triples

open Finset PowerSeries AperyConstants
open scoped PowerSeries
noncomputable section

local notation "R" => ℚ⟦X⟧

def rate (x y : R) : R := (derivative ℚ x)⁻¹ * derivative ℚ y

def residual (x y : R) : R := 2*y - x*rate x y

def Normal (x : R) : Prop := coeff 0 x = 0 ∧ coeff 1 x = 1

private theorem deriv_unit {x : R} (hx : Normal x) :
    constantCoeff (derivative ℚ x) ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_derivative,zero_add,hx.2]
  norm_num

theorem rate_spec {x : R} (hx : Normal x) (y : R) :
    derivative ℚ x * rate x y = derivative ℚ y := by
  rw [rate,← mul_assoc,PowerSeries.mul_inv_cancel _ (deriv_unit hx),one_mul]

theorem prod0 (x y : R) :
    coeff 0 (x*y) = coeff 0 x * coeff 0 y := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub]

theorem prod1 (x y : R) :
    coeff 1 (x*y) = coeff 0 x * coeff 1 y + coeff 1 x * coeff 0 y := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub]

theorem prod2 (x y : R) :
    coeff 2 (x*y) = coeff 0 x * coeff 2 y + coeff 1 x * coeff 1 y + coeff 2 x * coeff 0 y := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub]

theorem prod3 (x y : R) :
    coeff 3 (x*y) = coeff 0 x * coeff 3 y + coeff 1 x * coeff 2 y + coeff 2 x * coeff 1 y + coeff 3 x * coeff 0 y := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub]

theorem residual_coeff {x y : R} (hx : Normal x) (hy : Normal y) :
    coeff 0 (residual x y) = 0 ∧ coeff 1 (residual x y) = 1 ∧
      coeff 2 (residual x y) = coeff 2 x := by
  have h0 := congrArg (coeff 0) (rate_spec hx y)
  have h1 := congrArg (coeff 1) (rate_spec hx y)
  norm_num only [prod0,prod1,coeff_derivative,zero_add,one_add_one_eq_two,hx.2,hy.2,
    Nat.cast_zero,Nat.cast_one,mul_one,one_mul] at h0 h1
  rw [h0] at h1
  unfold residual
  simp only [two_mul,map_sub,map_add]
  simp only [prod0,prod1,prod2,hx.1,hy.1,hx.2,hy.2,h0,zero_mul,zero_add,one_mul,
    mul_one,sub_zero,true_and,add_sub_cancel_right]
  linarith

theorem separate_slope {x y c d : R} (hx : Normal x)
    (h : c * euler x + d * euler y = 0) : c = -d * rate x y := by
  have hd : derivative ℚ x ≠ 0 := fun hz ↦ deriv_unit hx (by rw [hz,map_zero])
  apply mul_left_cancel₀ (mul_ne_zero (show (X:R) ≠ 0 from X_ne_zero) hd)
  unfold euler at h
  rw [mul_assoc, mul_assoc, mul_left_comm (derivative ℚ x),rate_spec hx]
  linear_combination h

variable {x y H : Fin 3 → R}

/-- The two projected differences are separated by a 2-by-2 minor.
Only the first two coefficients of the series have to be inspected. -/
theorem minor_ne_zero (hx : ∀ i, Normal (x i)) (hy : ∀ i, Normal (y i))
    (h0 : ∀ i, coeff 0 (H i) = 0)
    (hne : (coeff 1 (H 1)-coeff 1 (H 0)) * (coeff 2 (x 2)-coeff 2 (x 0)) ≠
      (coeff 1 (H 2)-coeff 1 (H 0)) * (coeff 2 (x 1)-coeff 2 (x 0))) :
    (H 1-H 0) * (residual (x 2) (y 2)-residual (x 0) (y 0)) ≠
      (H 2-H 0) * (residual (x 1) (y 1)-residual (x 0) (y 0)) := by
  intro he
  have hc := congrArg (coeff 3) he
  have hr (i) := residual_coeff (hx i) (hy i)
  apply hne
  simpa only [prod3,map_sub,zero_mul,mul_zero,sub_self,zero_add,add_zero,
    h0,fun i ↦ (hr i).1,fun i ↦ (hr i).2.1,fun i ↦ (hr i).2.2] using hc

def values (x y : Fin 3 → R) : Fin 5 → R :=
  ![x 0,x 1,x 2,y 1-y 0,y 2-y 0]

def derivatives (x y : Fin 3 → R) : Fin 5 → Fin 3 → R :=
  ![![euler (x 0),0,0],![0,euler (x 1),0],![0,0,euler (x 2)],
    ![-euler (y 0),euler (y 1),0],![-euler (y 0),0,euler (y 2)]]

def weights : Fin 5 → ℕ := ![2,2,2,4,4]

def odd (H : Fin 3 → R) : Fin 5 → R := ![0,0,0,H 1-H 0,H 2-H 0]

set_option maxHeartbeats 900000 in
theorem trivial_kernel (hx : ∀ i, Normal (x i)) (hy : ∀ i, Normal (y i))
    (h0 : ∀ i, coeff 0 (H i) = 0)
    (hne : (coeff 1 (H 1)-coeff 1 (H 0)) * (coeff 2 (x 2)-coeff 2 (x 0)) ≠
      (coeff 1 (H 2)-coeff 1 (H 0)) * (coeff 2 (x 1)-coeff 2 (x 0)))
    (c : Fin 5 → R) (hd : ∀ i, ∑ j, c j * derivatives x y j i = 0)
    (hw : ∑ j, c j * ((weights j : R)*values x y j) = 0)
    (ho : ∑ j, c j * odd H j = 0) : ∀ j, c j = 0 := by

  have h4 : c 3 * (H 1-H 0) + c 4 * (H 2-H 0) = 0 := by
    simpa [odd,Fin.sum_univ_succ] using ho
  have ha : c 0 = -(-c 3-c 4) * rate (x 0) (y 0) := by
    apply separate_slope (hx 0)
    have h := hd 0
    simp [derivatives,Fin.sum_univ_succ] at h
    linear_combination h
  have hb : c 1 = -c 3 * rate (x 1) (y 1) := by
    apply separate_slope (hx 1)
    simpa [derivatives,Fin.sum_univ_succ] using hd 1
  have hc : c 2 = -c 4 * rate (x 2) (y 2) := by
    apply separate_slope (hx 2)
    simpa [derivatives,Fin.sum_univ_succ] using hd 2
  let Z := fun i ↦ residual (x i) (y i) - residual (x 0) (y 0)
  have h5 : c 3 * Z 1 + c 4 * Z 2 = 0 := by
    simp [weights,values,Fin.sum_univ_succ,ha,hb,hc] at hw
    dsimp [Z,residual]
    apply mul_left_cancel₀ (show (2:R) ≠ 0 by
      intro heq
      have hh := congrArg (constantCoeff : R →+* ℚ) heq
      rw [show (2:R) = 1+1 by ring,map_add,map_one,map_zero] at hh
      norm_num at hh)
    rw [mul_zero]
    linear_combination hw
  have hdet : (H 1-H 0)*Z 2 - (H 2-H 0)*Z 1 ≠ 0 := sub_ne_zero.mpr
    (minor_ne_zero hx hy h0 hne)
  have hu : c 3 = 0 := by
    apply mul_left_cancel₀ hdet
    rw [mul_zero]
    linear_combination Z 2 * h4 - (H 2-H 0) * h5
  have hv : c 4 = 0 := by
    apply mul_left_cancel₀ hdet
    rw [mul_zero]
    linear_combination (H 1-H 0) * h5 - Z 1 * h4
  intro j
  fin_cases j <;> simp [ha,hb,hc,hu,hv]

end
end BinomialPowerSums.Coincident.DigitTangent.Triples
