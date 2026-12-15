import BinomialPowerSums.OrdinaryCriticalEquation

/-!
# Testing a reciprocal integral singularity

At a nonzero point 1/b one can compute the two leading values and
the Euler derivative by a single recursion in the integers. Common
powers of b clear all denominators.
-/

namespace BinomialPowerSums.PascalRows

open Polynomial

noncomputable section

variable {r d : ℕ} {b : ℤ} {u : ℕ → ℂ}

noncomputable def atReciprocal (b : ℤ) (j : Fin (d+1)) : List (Fin (d+1) → ℤ) → ℤ
  | [] => 0
  | p::ps => p j * b ^ (ps.length+1) + atReciprocal b j ps

noncomputable def eulerAt (b : ℤ) (j : Fin (d+1)) : List (Fin (d+1) → ℤ) → ℤ
  | [] => 0
  | _::ps => atReciprocal b j ps + eulerAt b j ps

theorem atReciprocal_eq (hb : (b : ℂ) ≠ 0) (j : Fin (d+1)) (rows : List (Fin (d+1) → ℤ)) :
    (atReciprocal b j rows : ℂ) = (b:ℂ)^rows.length * (column j rows).eval (b:ℂ)⁻¹ := by
  induction rows with
  | nil => simp [atReciprocal,column]
  | cons p ps ih =>
    simp only [atReciprocal,Int.cast_add,Int.cast_mul,Int.cast_pow,ih,column,eval_add,
      eval_C,eval_mul,eval_X,List.length_cons,pow_succ]
    field_simp

theorem eulerAt_eq (hb : (b : ℂ) ≠ 0) (j : Fin (d+1)) (rows : List (Fin (d+1) → ℤ)) :
    (eulerAt b j rows : ℂ) = (b:ℂ)^rows.length *
      ((b:ℂ)⁻¹ * (column j rows).derivative.eval (b:ℂ)⁻¹) := by
  induction rows with
  | nil => simp [eulerAt,column]
  | cons p ps ih =>
    simp only [eulerAt,Int.cast_add,atReciprocal_eq hb,ih,column,derivative_add,derivative_C,
      derivative_mul,derivative_X,zero_add,one_mul,eval_add,eval_mul,eval_X,List.length_cons,pow_succ]
    field_simp

theorem critical_at_reciprocal (hd : 0 < d) (hb : b ≠ 0) (rows : List (Fin (d+1) → ℤ))
    (h : act u rows = 0)
    (h₀ : atReciprocal b (Fin.last d) rows = 0)
    (h₁ : eulerAt b (Fin.last d) rows ≠ 0)
    (h₂ : 2 * atReciprocal b ⟨d-1,by omega⟩ rows +
      eulerAt b (Fin.last d) rows * ((r:ℤ)-1-2*d) = 0) :
    SeedGalois.CriticalEquation u r d (b:ℂ)⁻¹ := by
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb
  have hx : (b:ℂ)^rows.length ≠ 0 := pow_ne_zero _ hb'
  refine critical_of_rows hd (inv_ne_zero hb') rows h ?_ ?_ ?_
  · apply (mul_eq_zero.mp _).resolve_left hx
    rw [← atReciprocal_eq hb',h₀,Int.cast_zero]
  · intro hz
    apply h₁
    apply Int.cast_injective (α:=ℂ)
    rw [eulerAt_eq hb', hz,mul_zero,mul_zero,Int.cast_zero]
  · have hh := congrArg (Int.cast (R:=ℂ)) h₂
    push_cast at hh
    rw [atReciprocal_eq hb',eulerAt_eq hb'] at hh
    apply (mul_eq_zero.mp _).resolve_left hx
    linear_combination hh / 2

end
end BinomialPowerSums.PascalRows
