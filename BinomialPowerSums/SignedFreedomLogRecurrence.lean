import BinomialPowerSums.SignedFreedomLogKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric

/-! The recurrence for the logarithmically marked Fourier coefficient. -/

namespace BinomialPowerSums.SignedFreedom.LogKernel

open FourierBeta Complex Real MeasureTheory intervalIntegral Set Finset
noncomputable section

private theorem LC_int : IntervalIntegrable (fun x ↦ Real.log (Real.cos (π*x))) volume
    (-(1/2):ℝ) (1/2) := by
  simpa only [Function.comp_apply,mul_div_cancel_left₀ _ pi_ne_zero] using
    (intervalIntegrable_log_cos (a:=π*(-(1/2))) (b:=π*(1/2))).comp_mul_left (c:=π)

private theorem L_int : IntervalIntegrable L volume (-(1/2):ℝ) (1/2) := by
  exact intervalIntegrable_const.add LC_int

theorem A_int (n k : ℕ) : IntervalIntegrable (A n k) volume (-(1/2):ℝ) (1/2) := by
  have h : IntervalIntegrable (fun x ↦ (L x:ℂ)) volume (-(1/2):ℝ) (1/2) :=
    ⟨L_int.1.ofReal,L_int.2.ofReal⟩
  exact h.continuousOn_mul (by unfold B phase; fun_prop)

theorem base : marked 0 0 = 0 := by
  have h : (∫ x in (-(1/2):ℝ)..(1/2), L x) = 0 := by
    unfold L
    rw [intervalIntegral.integral_add intervalIntegrable_const
      LC_int,
      intervalIntegral.integral_const,intervalIntegral.integral_comp_mul_left
        (fun x ↦ Real.log (Real.cos x)) pi_ne_zero]
    simp only [← Real.sin_pi_div_two_sub,
      intervalIntegral.integral_comp_sub_left (fun x ↦ Real.log (Real.sin x)) (π/2),
      show π/2-π*(1/2) = 0 by ring, show π/2-π*(-(1/2)) = π by ring,
      integral_log_sin_zero_pi,smul_eq_mul]
    field_simp
    ring
  simpa [marked,A,B,phase,intervalIntegral.integral_ofReal] using congrArg Complex.ofReal h

theorem binomial (N : ℕ) (k : ℤ) : kernel N k 0 =
    if 0 ≤ k then (N.choose k.toNat : ℂ) else 0 := by
  induction N generalizing k with
  | zero =>
    by_cases hk : k=0
    · subst k; norm_num [kernel,phase]
    have hh := kernel_mul_divisor 0 k 0
    have ne : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    have hz : kernel 0 k 0 = 0 := by simpa [divisor, ne] using hh
    rw [hz]
    split_ifs with h
    · rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k.toNat), Nat.cast_zero]
    · rfl
  | succ n ih =>
    rw [kernel_pascal, ih, ih]
    rcases lt_trichotomy k 0 with h | h | h
    · simp only [show ¬0 ≤ k by omega, show ¬0 ≤ k-1 by omega, if_false, add_zero]
    · subst k; simp
    · have hnat : k.toNat = (k-1).toNat+1 := by omega
      simp only [h.le, show 0 ≤ k-1 by omega, if_true, hnat, Nat.choose_succ_succ, Nat.cast_add]
      ring

private theorem B_val (n k : ℕ) :
    (∫ x in (-(1/2):ℝ)..(1/2), B n k x) = n.choose k := by
  simpa [B,kernel] using binomial n k

private theorem endpoints (n k : ℕ) :
    A (n+1) k (1/2) - A (n+1) k (-(1/2)) = 0 := by
  simp only [A,B,phase_cos,mul_neg,Real.cos_neg,show π*(1/2) = π/2 by ring,
    Real.cos_pi_div_two,Complex.ofReal_zero,mul_zero,zero_mul,zero_pow (Nat.succ_ne_zero _),sub_zero]

theorem step (n k : ℕ) :
    (k+1:ℂ)*marked (n+1) (k+1) =
      (n+1)*marked n k + ((n.choose k:ℂ) - (n+1).choose (k+1)/2) := by
  have hB (a b : ℕ) : IntervalIntegrable (B a b) volume (-(1/2):ℝ) (1/2) :=
    Continuous.intervalIntegrable (by unfold B phase; fun_prop) _ _
  have h1 := ((A_int n k).const_mul (n+1:ℂ)).sub ((A_int (n+1) (k+1)).const_mul (k+1:ℂ))
  have h2 := (hB n k).sub ((hB (n+1) (k+1)).div_const (2:ℂ))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (-(1/2):ℝ) ≤ 1/2 by norm_num) (A_cont n (k+1)).continuousOn (dA n k)
    ((h1.add h2).const_mul (2*π*I:ℂ))
  rw [endpoints,intervalIntegral.integral_const_mul,intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_sub ((A_int n k).const_mul _) ((A_int _ _).const_mul _),
    intervalIntegral.integral_sub (hB n k) ((hB _ _).div_const _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div,B_val,B_val] at h
  have ht : 2*π*I ≠ (0:ℂ) := by exact mul_ne_zero (by exact_mod_cast (show 2*π ≠ 0 by positivity)) I_ne_zero
  unfold marked
  linear_combination -(mul_eq_zero.mp h |>.resolve_left ht)

def H (n : ℕ) : ℂ := ∑ j ∈ range n, (j+1:ℂ)⁻¹

private theorem next (n k : ℕ)
    (h : marked n k = n.choose k * (H n - (H k + H (n-k))/2)) :
    marked (n+1) (k+1) =
      (n+1).choose (k+1) * (H (n+1) - (H (k+1) + H (n+1-(k+1)))/2) := by
  have he (a : ℕ) : H (a+1) = H a + (a+1:ℂ)⁻¹ := by rw [H,H,sum_range_succ]
  have hc : (n+1:ℂ)*n.choose k = (n+1).choose (k+1)*(k+1:ℂ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hn : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hk : (k+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  apply mul_left_cancel₀ hk
  rw [step,h,he,he,Nat.succ_sub_succ]
  rw [show (n.choose k:ℂ) = (n+1).choose (k+1)*(k+1:ℂ)/(n+1:ℂ) from
    (eq_div_iff hn).mpr ((mul_comm _ _).trans hc)]
  field_simp
  ring

theorem marked_eq (n k : ℕ) (hk : k ≤ n) :
    marked n k = n.choose k * (H n - (H k + H (n-k))/2) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [base,H]
  | succ n ih =>
    cases k with
    | zero =>
      rw [reflect, next n n (ih n le_rfl)]
      simp [H,add_comm]
    | succ k => exact next n k (ih k (by omega))

end
end BinomialPowerSums.SignedFreedom.LogKernel
