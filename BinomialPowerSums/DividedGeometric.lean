import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Rational generating function for products of finite geometric sums

Each block is a real parameter and a choice of either generating variable.
Applying its multiplicative divided difference to the geometric series
inserts exactly the finite geometric sum in that index. Induction proves
both equality and convergence for an arbitrary list of blocks.
-/

namespace BinomialPowerSums.HarmonicPeriods
open Finset

noncomputable section

/-- Rational function obtained by taking one multiplicative divided
difference for each selected cube block. -/
def dividedGeometric : List (Bool × ℝ) → ℂ → ℂ → ℂ
  | [], A, B => (1 - (A+B))⁻¹
  | (side,v)::rest, A, B =>
      (dividedGeometric rest A B - dividedGeometric rest
        (if side then A else (v:ℂ)*A) (if side then (v:ℂ)*B else B)) / (1-v)

/-- Total-degree contribution with geometric weights in the chosen indices. -/
def dividedShell (steps : List (Bool × ℝ)) (n : ℕ) (A B : ℂ) : ℂ :=
  ∑ k ∈ range (n+1), (n.choose k:ℂ)*A^(n-k)*B^k *
    (steps.map fun s ↦ ∑ i ∈ range (if s.1 then k else n-k), (s.2:ℂ)^i).prod

private theorem shell_step (side : Bool) (v : ℝ) (hv : v<1)
    (steps : List (Bool × ℝ)) (n : ℕ) (A B : ℂ) :
    dividedShell ((side,v)::steps) n A B =
      (dividedShell steps n A B - dividedShell steps n
        (if side then A else (v:ℂ)*A) (if side then (v:ℂ)*B else B)) / (1-v) := by
  have hv' : (1:ℂ)-(v:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv.ne')
  apply (eq_div_iff hv').mpr
  rw [dividedShell, dividedShell, dividedShell, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  simp only [List.map_cons, List.prod_cons]
  have h := geom_sum_mul_neg (v:ℂ) (if side then k else n-k)
  cases side <;> simp only [Bool.false_eq_true, if_false, if_true, mul_pow] at h ⊢ <;>
    linear_combination (n.choose k:ℂ)*A^(n-k)*B^k *
      (steps.map fun s ↦ ∑ i ∈ range (if s.1 then k else n-k), (s.2:ℂ)^i).prod * h

/-- The exact rational sum and convergence radius hold for any interior
values of all the real block parameters. -/
theorem hasSum_dividedShell (steps : List (Bool × ℝ)) (A B : ℂ)
    (hab : ‖A‖+‖B‖<1) (hv : ∀ s ∈ steps, 0 ≤ s.2 ∧ s.2 < 1) :
    HasSum (fun n ↦ dividedShell steps n A B) (dividedGeometric steps A B) := by
  induction steps generalizing A B with
  | nil =>
    have H := hasSum_geometric_of_norm_lt_one ((norm_add_le A B).trans_lt hab)
    apply H.congr_fun
    intro n
    rw [dividedShell, add_comm A B, add_pow]
    apply sum_congr rfl
    intro k _
    simp only [List.map_nil,List.prod_nil,mul_one]
    ring
  | cons s steps ih =>
    obtain ⟨side,v⟩ := s
    obtain ⟨hv0,hv1⟩ := hv (side,v) (List.mem_cons_self ..)
    have hrest (s) (hs : s ∈ steps) := hv s (List.mem_cons_of_mem _ hs)
    have hnorm : ‖(v:ℂ)‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hv0] using hv1.le
    have hscaled : ‖if side then A else (v:ℂ)*A‖ + ‖if side then (v:ℂ)*B else B‖ < 1 := by
      cases side <;> simp only [Bool.false_eq_true, if_false, if_true, norm_mul]
      · exact lt_of_le_of_lt (add_le_add (mul_le_of_le_one_left (norm_nonneg A) hnorm) le_rfl) hab
      · exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg B) hnorm)) hab
    apply ((ih A B hab hrest).sub (ih _ _ hscaled hrest)).div_const (1-(v:ℂ)) |>.congr_fun
    intro n
    exact shell_step side v hv1 steps n A B

end
end BinomialPowerSums.HarmonicPeriods
