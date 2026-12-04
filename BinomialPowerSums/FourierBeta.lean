import BinomialPowerSums.Companions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Fourier integrals for the deformed binomial row

Multiplication of the trigonometric polynomial by `1+exp(2πix)` produces
Pascal's recursion. Clearing the same consecutive linear factors in the
Fourier frequency gives the beta integral with no gamma-function argument.
-/

namespace BinomialPowerSums.FourierBeta

open Complex Finset intervalIntegral
open scoped BigOperators

noncomputable section

def phase (w x : ℝ) : ℂ := Complex.exp ((2*Real.pi*w:ℝ)*I*x)

def kernel (N : ℕ) (k : ℤ) (t : ℝ) : ℂ :=
  ∫ x in (-(1/2):ℝ)..(1/2), (1+phase 1 x)^N * phase (t-k) x

/-- The product of linear factors clearing the shifted Fourier coefficient. -/
def divisor (N : ℕ) (k : ℤ) (t : ℝ) : ℂ :=
  ∏ h ∈ range (N+1), ((t:ℂ)-k+h)

private theorem phase_add (v w x : ℝ) : phase (v+w) x = phase v x * phase w x := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_integral (s : ℝ) :
    (∫ x in (-(1/2):ℝ)..(1/2), phase s x) * (s:ℂ) = Real.sin (Real.pi*s) / (Real.pi:ℂ) := by
  by_cases hs : s=0
  · simp [hs]
  have hr : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs
  unfold phase
  rw [integral_exp_mul_complex (by push_cast; exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr) hs') I_ne_zero)]
  have he : (↑(2*Real.pi*s)*I) * ((1/2:ℝ):ℂ) = (↑(Real.pi*s):ℂ)*I := by push_cast; ring
  have hm : (↑(2*Real.pi*s)*I) * ((-(1/2):ℝ):ℂ) = -(↑(Real.pi*s):ℂ)*I := by push_cast; ring
  rw [he, hm, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
  push_cast
  field_simp
  ring

theorem kernel_pascal (N : ℕ) (k : ℤ) (t : ℝ) :
    kernel (N+1) k t = kernel N k t + kernel N (k-1) t := by
  unfold kernel
  rw [← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [show t-(k-1:ℤ) = 1+(t-(k:ℝ)) by push_cast; ring, phase_add, pow_succ]
    ring
  all_goals exact Continuous.intervalIntegrable (by unfold phase; fun_prop) _ _

private theorem divisor_succ_end (N : ℕ) (k : ℤ) (t : ℝ) :
    divisor (N+1) k t = divisor N k t * ((t:ℂ)-k+(N+1)) := by
  simp [divisor, prod_range_succ]

private theorem divisor_succ_start (N : ℕ) (k : ℤ) (t : ℝ) :
    divisor (N+1) k t = divisor N (k-1) t * ((t:ℂ)-k) := by
  unfold divisor
  rw [prod_range_succ']
  congr 1
  · apply prod_congr rfl; intro h _; push_cast; ring
  · simp

/-- The cleared Fourier-beta identity, valid at the poles as well as away
from the integer lattice. -/
theorem kernel_mul_divisor (N : ℕ) (k : ℤ) (t : ℝ) :
    kernel N k t * divisor N k t =
      (-1:ℂ)^k * (Real.sin (Real.pi*t):ℂ) / Real.pi * N.factorial := by
  induction N generalizing k with
  | zero =>
    have h := phase_integral (t-k)
    have he : Real.sin (Real.pi*(t-k)) = (-1:ℝ)^k * Real.sin (Real.pi*t) := by
      rw [show Real.pi*(t-k) = Real.pi*t-k*Real.pi by ring, Real.sin_sub_int_mul_pi]
    simpa [kernel, divisor, he] using h
  | succ N ih =>
    rw [kernel_pascal, add_mul]
    conv_lhs =>
      lhs; rw [divisor_succ_end, ← mul_assoc, ih]
    conv_lhs =>
      rhs; rw [divisor_succ_start, ← mul_assoc, ih]
    rw [zpow_sub_one₀ (by norm_num : (-1:ℂ) ≠ 0), Nat.factorial_succ]
    push_cast
    simp only [inv_neg, inv_one]
    ring

/-- Polynomial factors in the reciprocal deformation, before inversion. -/
def sideFactor (k : ℕ) (t : ℝ) : ℂ :=
  ∏ h ∈ range k, (1 - (t:ℂ)/((h:ℂ)+1))

@[simp] theorem sideFactor_zero (k : ℕ) : sideFactor k 0 = 1 := by simp [sideFactor]

private theorem step_factor (k : ℕ) (t : ℝ) :
    ((k+1).factorial:ℂ)*sideFactor (k+1) t =
      (k.factorial:ℂ)*sideFactor k t * ((k:ℂ)+1-t) := by
  rw [sideFactor, prod_range_succ, Nat.factorial_succ]
  change ((k+1)*k.factorial:ℕ) * (sideFactor k t * (1-(t:ℂ)/((k:ℂ)+1))) = _
  push_cast
  have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

private theorem divisor_row (k l : ℕ) (t : ℝ) :
    divisor (k+l) k t = (-1:ℂ)^k * ((k.factorial:ℂ)*sideFactor k t) *
      ((l.factorial:ℂ)*sideFactor l (-t)) * t := by
  induction k with
  | zero =>
    induction l with
    | zero => simp [divisor, sideFactor]
    | succ l ih =>
      simp only [Nat.zero_add] at ih ⊢
      rw [divisor_succ_end, ih, step_factor]
      push_cast
      ring
  | succ k ih =>
    rw [show k+1+l = (k+l)+1 by omega, divisor_succ_start]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [ih, step_factor, pow_succ]
    push_cast
    ring

private theorem kernel_at_zero (N : ℕ) (k : ℤ) : kernel N k 0 =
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

/-- At an arbitrary real deformation parameter, the finite row Fourier
integral is the binomial coefficient times sinc, divided by the two side
products. The cleared identity also holds when a side product vanishes. -/
theorem kernel_deformed_row (k l : ℕ) (t : ℝ) :
    kernel (k+l) k t * sideFactor k t * sideFactor l (-t) =
      ((k+l).choose k : ℂ) * Real.sinc (Real.pi*t) := by
  by_cases ht : t=0
  · subst t
    simp [kernel_at_zero]
  have htC : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have h := kernel_mul_divisor (k+l) (k:ℤ) t
  rw [divisor_row, zpow_natCast] at h
  have hf : (((k+l).choose k : ℂ)*k.factorial*l.factorial) = (k+l).factorial := by
    exact_mod_cast (show (k+l).choose k*k.factorial*l.factorial=(k+l).factorial from by
      rw [← Nat.choose_symm (Nat.le_add_right k l), Nat.add_sub_cancel_left]
      exact Nat.add_choose_mul_factorial_mul_factorial k l)
  rw [← hf] at h
  have hk : ((k.factorial:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hl : ((l.factorial:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht)]
  push_cast
  field_simp at h ⊢
  push_cast at h
  linear_combination h

end
end BinomialPowerSums.FourierBeta
