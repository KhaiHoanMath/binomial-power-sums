import BinomialPowerSums.OrdinaryCriticalRows

/-!
# From falling-factorial rows to an indicial equation

Writing each row in the falling-factorial basis gives the ordinary
derivative coefficients directly. At a nonzero singularity only two
columns are needed to test the leading zero and the indicial exponent.
-/

namespace BinomialPowerSums.PascalRows

open Polynomial Finset
open scoped PowerSeries

noncomputable section

variable {r d : ℕ} {z : ℂ} {u : ℕ → ℂ}

noncomputable def column (j : Fin (d+1)) : List (Fin (d+1) → ℤ) → ℂ[X]
  | [] => 0
  | p::ps => C (p j : ℂ) + X * column j ps

theorem falling_coeff (f : ℕ → ℂ) (i n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ i * (PowerSeries.derivative ℂ)^[i] (PowerSeries.mk f)) =
    (descPochhammer ℂ i).eval (n : ℂ) * f n := by
  rw [PowerSeries.coeff_X_pow_mul', descPochhammer_eval_eq_descFactorial]
  by_cases hi : i ≤ n
  · rw [if_pos hi, PowerSeries.coeff_iterate_derivative, PowerSeries.coeff_mk,
      Nat.sub_add_cancel hi]
    have h : (n-i+1).ascFactorial i = n.descFactorial i := by
      simpa only [Nat.sub_add_cancel hi] using (Nat.add_descFactorial_eq_ascFactorial (n-i) i).symm
    rw [h]
  · rw [if_neg hi,Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hi),
      Nat.cast_zero, zero_mul]

private theorem diag_eq (u : ℕ → ℂ) (p : Fin (d+1) → ℤ) :
    diag u p = ∑ i, PowerSeries.C (p i : ℂ) *
        (PowerSeries.X ^ i.val * (PowerSeries.derivative ℂ)^[i.val] (PowerSeries.mk u)) := by
  ext n
  simp only [diag,PowerSeries.coeff_mk,map_sum,PowerSeries.coeff_C_mul,falling_coeff,rowPoly,
    sum_mul,mul_assoc]

theorem equation_of_rows (u : ℕ → ℂ) (rows : List (Fin (d+1) → ℤ)) :
    act u rows = ∑ i, ((column i rows * X^i.val : ℂ[X]) : ℂ⟦X⟧) *
        (PowerSeries.derivative ℂ)^[i.val] (PowerSeries.mk u) := by
  induction rows with
  | nil => simp [act,column]
  | cons p ps ih =>
    rw [act,diag_eq,ih,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [column,Polynomial.coe_mul,coe_X,Polynomial.coe_add,coe_C,Polynomial.coe_pow]
    ring

theorem critical_of_rows (hd : 0 < d) (hz : z ≠ 0)
    (rows : List (Fin (d+1) → ℤ)) (h : act u rows = 0)
    (h₀ : (column (Fin.last d) rows).eval z = 0)
    (h₁ : (column (Fin.last d) rows).derivative.eval z ≠ 0)
    (h₂ : (column ⟨d-1,by omega⟩ rows).eval z + z*(column (Fin.last d) rows).derivative.eval z *
        (((r:ℂ)-3)/2 - ((d:ℂ)-1)) = 0) :
    SeedGalois.CriticalEquation u r d z := by
  rw [equation_of_rows] at h
  refine ⟨fun i => column i rows * X^i.val,h,?_,?_,?_⟩
  · rw [eval_mul,h₀,zero_mul]
  · simp only [derivative_mul,eval_add,eval_mul,h₀,zero_mul,add_zero,eval_pow,eval_X]
    exact mul_ne_zero h₁ (pow_ne_zero _ hz)
  · simp only [derivative_mul,eval_add,eval_mul,h₀,zero_mul,add_zero,eval_pow,eval_X,
      Fin.val_last]
    have he : z^d = z^(d-1)*z := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [he]
    linear_combination z^(d-1)*h₂

end
end BinomialPowerSums.PascalRows
