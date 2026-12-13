import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Centering the row polynomials of Proposition A.4

On the line with real part `-(h+1)/2`, the outer two factors pair into
a negative quadratic. Removing them leaves a row of length `h-2`. The
sine and cosine change sign at each step of this recursion.
-/

namespace BinomialPowerSums.MixedMoments

open Finset
open scoped Real

noncomputable section

/-- The rising factorial `(z+1)_h`. -/
def row (h : ℕ) (z : ℂ) : ℂ := ∏ i ∈ range h, (z + ((i+1:ℕ):ℂ))

/-- The center of the row translated by an imaginary variable. -/
def center (h : ℕ) (y : ℝ) : ℂ := -((h:ℂ)+1)/2 + y * Complex.I

theorem center_step (h : ℕ) (y : ℝ) : center (h+2) y = center h y - 1 := by
  unfold center
  push_cast
  ring

private theorem row_step (h : ℕ) (y : ℝ) :
    row (h+2) (center (h+2) y) =
      -(row h (center h y) * ((y:ℂ)^2 + (((h:ℂ)+1)/2)^2)) := by
  have ht (i : ℕ) : center h y - 1 + (((i+1)+1:ℕ):ℂ) =
      center h y + ((i+1:ℕ):ℂ) := by push_cast; ring
  have hp : center h y * (center h y - 1 + (((h+1)+1:ℕ):ℂ)) =
      -((y:ℂ)^2 + (((h:ℂ)+1)/2)^2) := by
    unfold center
    push_cast
    linear_combination (y:ℂ)^2 * Complex.I_sq
  rw [center_step,row,prod_range_succ,prod_range_succ']
  rw [ht h] at hp
  simp_rw [ht]
  rw [show center h y - 1 + (((0+1):ℕ):ℂ) = center h y by simp,
    mul_assoc,hp,mul_neg]
  rfl

theorem row_even (a : ℕ) (y : ℝ) :
    row (2*a) (center (2*a) y) =
      (-1:ℂ)^a * ∏ k ∈ range a, ((y:ℂ)^2 + ((k:ℂ)+1/2)^2) := by
  induction a with
  | zero => simp [row]
  | succ a ih =>
    rw [Nat.mul_succ,row_step,ih,prod_range_succ,pow_succ]
    push_cast
    ring

theorem row_odd (a : ℕ) (y : ℝ) :
    row (2*a+1) (center (2*a+1) y) =
      ((-1:ℂ)^a * Complex.I) * y * ∏ k ∈ range a, ((y:ℂ)^2 + ((k:ℂ)+1)^2) := by
  induction a with
  | zero =>
    simp [row,center]
    ring
  | succ a ih =>
    rw [show 2*(a+1)+1 = (2*a+1)+2 by omega,row_step,ih,prod_range_succ,pow_succ]
    push_cast
    ring

private theorem angle_step (h : ℕ) (y : ℝ) :
    (π:ℂ)*center (h+2) y = (π:ℂ)*center h y - π := by rw [center_step,mul_sub,mul_one]

theorem sin_even (a : ℕ) (y : ℝ) :
    Complex.sin (π * center (2*a) y) = -((-1:ℂ)^a) * Real.cosh (π*y) := by
  induction a with
  | zero =>
    rw [show (π:ℂ) * center (2*0) y = ((π*y:ℝ):ℂ)*Complex.I - π/2 by
      simp [center]; ring, Complex.sin_sub_pi_div_two, Complex.cos_mul_I]
    simp
  | succ a ih =>
    rw [Nat.mul_succ,angle_step,Complex.sin_sub_pi,ih,pow_succ]
    ring

theorem sin_odd (a : ℕ) (y : ℝ) :
    Complex.sin (π * center (2*a+1) y) =
      (-((-1:ℂ)^a) * Complex.I) * Real.sinh (π*y) := by
  induction a with
  | zero =>
    rw [show (π:ℂ) * center (2*0+1) y = ((π*y:ℝ):ℂ)*Complex.I - π by
      simp [center]; ring, Complex.sin_sub_pi, Complex.sin_mul_I]
    simp
    ring
  | succ a ih =>
    rw [show 2*(a+1)+1 = (2*a+1)+2 by omega,angle_step,Complex.sin_sub_pi,ih,pow_succ]
    ring

theorem cos_odd (a : ℕ) (y : ℝ) :
    Complex.cos (π * center (2*a+1) y) = -((-1:ℂ)^a) * Real.cosh (π*y) := by
  induction a with
  | zero =>
    rw [show (π:ℂ) * center (2*0+1) y = ((π*y:ℝ):ℂ)*Complex.I - π by
      simp [center]; ring, Complex.cos_sub_pi, Complex.cos_mul_I]
    simp
  | succ a ih =>
    rw [show 2*(a+1)+1 = (2*a+1)+2 by omega,angle_step,Complex.cos_sub_pi,ih,pow_succ]
    ring

end
end BinomialPowerSums.MixedMoments
