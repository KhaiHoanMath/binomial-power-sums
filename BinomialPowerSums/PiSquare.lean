/-
The integral identities and bounds in the first part of this file adapt
Mathlib.Analysis.Real.Pi.Irrational, copyright (c) 2022 Bhavik Mehta,
licensed under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Real.Pi.Irrational

/-! # Irrationality of the square of π

Cartwright's integral recurrence at θ = π/2 involves only θ² after
normalization. A rational value of θ² would give a sequence of strictly
positive integers tending to zero.
-/

namespace BinomialPowerSums.Cartwright

open intervalIntegral MeasureTheory.MeasureSpace Set Polynomial Real Filter
open scoped Nat

noncomputable section

private def I (n : ℕ) (θ : ℝ) : ℝ := ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ)

variable {n : ℕ} {θ : ℝ}

private lemma I_zero : I 0 θ * θ = 2 * sin θ := by
  rw [mul_comm, I]
  simp [mul_integral_comp_mul_right, two_mul]


private lemma recursion' (n : ℕ) :
    I (n + 1) θ * θ ^ 2 = - (2 * 2 * ((n + 1) * (0 ^ n * cos θ))) +
      2 * (n + 1) * (2 * n + 1) * I n θ - 4 * (n + 1) * n * I (n - 1) θ := by
  rw [I]
  let f (x : ℝ) : ℝ := 1 - x ^ 2
  let u₁ (x : ℝ) : ℝ := f x ^ (n + 1)
  let u₁' (x : ℝ) : ℝ := - (2 * (n + 1) * x * f x ^ n)
  let v₁ (x : ℝ) : ℝ := sin (x * θ)
  let v₁' (x : ℝ) : ℝ := cos (x * θ) * θ
  let u₂ (x : ℝ) : ℝ := x * (f x) ^ n
  let u₂' (x : ℝ) : ℝ := (f x) ^ n - 2 * n * x ^ 2 * (f x) ^ (n - 1)
  let v₂ (x : ℝ) : ℝ := cos (x * θ)
  let v₂' (x : ℝ) : ℝ := -sin (x * θ) * θ
  have hfd : Continuous f := by fun_prop
  have hu₁d : Continuous u₁' := by fun_prop
  have hv₁d : Continuous v₁' := by fun_prop
  have hu₂d : Continuous u₂' := by fun_prop
  have hv₂d : Continuous v₂' := by fun_prop
  have hu₁_eval_one : u₁ 1 = 0 := by simp only [u₁, f]; simp
  have hu₁_eval_neg_one : u₁ (-1) = 0 := by simp only [u₁, f]; simp
  have t : u₂ 1 * v₂ 1 - u₂ (-1) * v₂ (-1) = 2 * (0 ^ n * cos θ) := by simp [u₂, v₂, f, ← two_mul]
  have hf (x) : HasDerivAt f (- 2 * x) x := by
    convert! (hasDerivAt_pow 2 x).const_sub 1 using 1
    simp
  have hu₁ (x) : HasDerivAt u₁ (u₁' x) x := by
    convert! (hf x).pow _ using 1
    simp only [Nat.add_succ_sub_one, u₁', Nat.cast_add_one]
    ring
  have hv₁ (x) : HasDerivAt v₁ (v₁' x) x := (hasDerivAt_mul_const θ).sin
  have hu₂ (x) : HasDerivAt u₂ (u₂' x) x := by
    convert! (hasDerivAt_id' x).fun_mul ((hf x).fun_pow _) using 1
    simp only [u₂']
    ring
  have hv₂ (x) : HasDerivAt v₂ (v₂' x) x := (hasDerivAt_mul_const θ).cos
  convert_to (∫ (x : ℝ) in (-1)..1, u₁ x * v₁' x) * θ = _ using 1
  · simp_rw [u₁, v₁', f, ← intervalIntegral.integral_mul_const, sq θ, mul_assoc]
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₁ x) (fun x _ => hv₁ x)
    (hu₁d.intervalIntegrable _ _) (hv₁d.intervalIntegrable _ _), hu₁_eval_one, hu₁_eval_neg_one,
    zero_mul, zero_mul, sub_zero, zero_sub, ← integral_neg, ← integral_mul_const]
  convert_to ((-2 : ℝ) * (n + 1)) * ∫ (x : ℝ) in (-1)..1, (u₂ x * v₂' x) = _ using 1
  · rw [← integral_const_mul]
    congr 1 with x
    dsimp [u₁', v₁, u₂, v₂']
    ring
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₂ x) (fun x _ => hv₂ x)
    (hu₂d.intervalIntegrable _ _) (hv₂d.intervalIntegrable _ _),
    mul_sub, t, neg_mul, neg_mul, neg_mul, sub_neg_eq_add]
  have (x : _) : u₂' x = (2 * n + 1) * f x ^ n - 2 * n * f x ^ (n - 1) := by
    cases n with
    | zero => simp [u₂']
    | succ n => ring!
  simp_rw [this, sub_mul, mul_assoc _ _ (v₂ _)]
  have : Continuous v₂ := by fun_prop
  rw [mul_mul_mul_comm, integral_sub, mul_sub, add_sub_assoc]
  · congr 1
    simp_rw [integral_const_mul]
    ring!
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _


private lemma recursion (n : ℕ) :
    I (n + 2) θ * θ ^ 2 =
      2 * (n + 2) * (2 * n + 3) * I (n + 1) θ - 4 * (n + 2) * (n + 1) * I n θ := by
  rw [recursion' (n + 1)]
  push_cast
  ring


private lemma I_one : I 1 θ * θ ^ 3 = 4 * sin θ - 4 * θ * cos θ := by
  rw [_root_.pow_succ, ← mul_assoc, recursion' 0, sub_mul, add_mul, mul_assoc _ (I 0 θ), I_zero]
  ring

private lemma I_pos : 0 < I n (π / 2) := by
  refine integral_pos (by simp) (by fun_prop) ?_ ⟨0, by simp⟩
  refine fun x hx => mul_nonneg (pow_nonneg ?_ _) ?_
  · rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
  nlinarith [hx.1, hx.2, pi_pos]


private lemma I_le (n : ℕ) : I n (π / 2) ≤ 2 := by
  rw [← norm_of_nonneg I_pos.le]
  refine (norm_integral_le_of_norm_le_const ?_).trans (show (1 : ℝ) * _ ≤ _ by norm_num)
  intro x hx
  simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, mem_Ioc] at hx
  rw [norm_eq_abs, abs_mul, abs_pow]
  refine mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ?_) (abs_nonneg _) (abs_cos_le_one _)
  rw [abs_le]
  constructor <;> nlinarith


/-- Multiplying the integral by the indicated power of θ and dividing out
the factorial leaves a recurrence with polynomial coefficients in θ². -/
private def scaled (n : ℕ) (θ : ℝ) := I n θ * θ^(2*n+1) / n.factorial

private theorem scaled_succ_succ (n : ℕ) (θ : ℝ) :
    scaled (n+2) θ = 2*(2*n+3)*scaled (n+1) θ - 4*θ^2*scaled n θ := by
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  have hr := recursion (θ := θ) n
  unfold scaled
  rw [show 2*(n+2)+1 = (2*n+1)+2+2 by omega, show 2*(n+1)+1 = (2*n+1)+2 by omega]
  simp only [pow_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  field_simp
  linear_combination θ^(2*n+1) * θ^2 * hr

private def numerator (a : ℤ) (b : ℕ) : ℕ → ℤ
  | 0 => 2
  | 1 => 4*b
  | n+2 => 2*b*(2*n+3)*numerator a b (n+1) - 4*a*b*numerator a b n

private theorem numerator_eq (a : ℤ) (b : ℕ) (hab : (π/2)^2 * b = (a:ℝ)) (n : ℕ) :
    (numerator a b n : ℝ) = (b:ℝ)^n * scaled n (π/2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [numerator, scaled, I_zero]
  | one =>
    have h : I 1 (π/2) * (π/2)^3 = 4 := by simpa using (I_one (θ := π/2))
    simp [numerator, scaled, h, show 2*1+1 = 3 by decide]
    ring
  | more n h₀ h₁ =>
    simp only [numerator, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
      h₀, h₁, scaled_succ_succ, pow_succ, ← hab]
    ring

/-- The square of π is irrational. -/
theorem irrational_pi_sq : Irrational (π^2) := by
  have half : Irrational ((π/2)^2) := by
    rintro ⟨q,hq⟩
    have hab : (π/2)^2 * q.den = (q.num:ℝ) := by
      rw [← hq]
      exact_mod_cast Rat.mul_den_eq_num q
    let a := q.num
    let b := q.den
    let θ := π/2
    have hb : 0 < b := q.den_pos
    have hθ : 0 < θ := pi_div_two_pos
    have H (n : ℕ) : (numerator a b n:ℝ) =
        ((b:ℝ)*θ^2)^n / n.factorial * θ * I n θ := by
      rw [numerator_eq a b hab]
      dsimp only [scaled, θ]
      rw [mul_pow, pow_succ, pow_mul]
      ring
    have ht := ((FloorSemiring.tendsto_pow_div_factorial_atTop ((b:ℝ)*θ^2)).mul_const θ).mul_const 2
    have ht' : Tendsto (fun n : ℕ ↦ ((b:ℝ)*θ^2)^n / n.factorial * θ * 2) atTop (nhds 0) := by simpa using ht
    obtain ⟨n, hn⟩ := (ht'.eventually_lt_const (by norm_num : (0:ℝ) < 1)).exists
    have hcoef : 0 < ((b:ℝ)*θ^2)^n / n.factorial * θ := by positivity
    have hl : 0 < (numerator a b n:ℝ) := by rw [H]; exact mul_pos hcoef I_pos
    have hu : (numerator a b n:ℝ) < 1 := by
      rw [H]
      exact (mul_le_mul_of_nonneg_left (I_le n) hcoef.le).trans_lt hn
    have hl' : 0 < numerator a b n := by exact_mod_cast hl
    have hu' : numerator a b n < 1 := by exact_mod_cast hu
    omega
  rintro ⟨q,hq⟩
  apply half
  refine ⟨q/4, ?_⟩
  push_cast
  rw [hq]
  ring

end
end BinomialPowerSums.Cartwright
