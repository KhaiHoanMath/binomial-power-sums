import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A strictly positive determinant for distinct ordinary exponents

The first two companion coefficients lead to `(2^n-1)/(n+1)`.
Its increasing successive differences give a positive divided-difference
determinant for every ordered triple of positive indices.
-/
namespace BinomialPowerSums.CoincidentConvexity
open Finset

def height (n : ℕ) : ℚ := ((2:ℚ)^n-1)/((n:ℚ)+1)

theorem second_difference (n : ℕ) :
    height (n+2)-2*height (n+1)+height n =
      ((2:ℚ)^n*((n:ℚ)^2+n+2)-2)/
        (((n:ℚ)+1)*((n:ℚ)+2)*((n:ℚ)+3)) := by
  have h₁ : (n:ℚ)+1 ≠ 0 := by positivity
  have h₂ : (n:ℚ)+2 ≠ 0 := by positivity
  have h₃ : (n:ℚ)+3 ≠ 0 := by positivity
  simp only [height,Nat.cast_add,Nat.cast_ofNat,pow_add,pow_one]
  norm_num
  field_simp
  ring

theorem second_difference_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < height (n+2)-2*height (n+1)+height n := by
  rw [second_difference]
  apply div_pos
  · have hnq : (1:ℚ) ≤ n := by exact_mod_cast hn
    have hp : (1:ℚ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have hm := mul_le_mul_of_nonneg_right hp
      (show (0:ℚ) ≤ (n:ℚ)^2+n+2 by positivity)
    nlinarith [sq_nonneg (n:ℚ)]
  · positivity

private theorem shifted_slope_strictMono :
    StrictMono (fun n : ℕ => height (n+2)-height (n+1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := second_difference_pos (n := n+1) (by omega)
  simp only [Nat.add_assoc] at h ⊢
  norm_num at h ⊢
  linarith

theorem slope_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    height (m+1)-height m < height (n+1)-height n := by
  have hn : 1 ≤ n := by omega
  have hm₁ : m-1+1=m := by omega
  have hm₂ : m-1+2=m+1 := by omega
  have hn₁ : n-1+1=n := by omega
  have hn₂ : n-1+2=n+1 := by omega
  simpa only [hm₁,hm₂,hn₁,hn₂] using
    shifted_slope_strictMono (show m-1<n-1 by omega)

theorem secant_det_pos {s r t : ℕ} (hs : 1 ≤ s) (hsr : s < r) (hrt : r < t) :
    0 < ((r:ℚ)-s)*(height t-height s)-((t:ℚ)-s)*(height r-height s) := by
  have hleft : height r-height s <
      ((r-s:ℕ):ℚ)*(height (r+1)-height r) := by
    have h := Finset.sum_lt_sum_of_nonempty (show (Ico s r).Nonempty from ⟨s,by simp [hsr]⟩)
      (f := fun i => height (i+1)-height i)
      (g := fun _ => height (r+1)-height r)
      (fun i hi => slope_lt (by have := (mem_Ico.mp hi).1; omega) (mem_Ico.mp hi).2)
    simp [Finset.sum_Ico_sub height hsr.le] at h
    linarith
  have hright : ((t-r:ℕ):ℚ)*(height (r+1)-height r) ≤ height t-height r := by
    have h := Finset.sum_le_sum (s := Ico r t)
      (f := fun _ => height (r+1)-height r)
      (g := fun i => height (i+1)-height i) (fun i hi => by
        have hri := (mem_Ico.mp hi).1
        rcases lt_or_eq_of_le hri with hri|rfl
        · exact (slope_lt (by omega) hri).le
        · exact le_rfl)
    simp [Finset.sum_Ico_sub height hrt.le] at h
    linarith
  simp only [Nat.cast_sub hsr.le,Nat.cast_sub hrt.le] at hleft hright
  have hL : (0:ℚ) < (r:ℚ)-s := sub_pos.mpr (by exact_mod_cast hsr)
  have hR : (0:ℚ) < (t:ℚ)-r := sub_pos.mpr (by exact_mod_cast hrt)
  have h₁ := mul_lt_mul_of_pos_left hleft hR
  have h₂ := mul_le_mul_of_nonneg_left hright hL.le
  nlinarith

end BinomialPowerSums.CoincidentConvexity
