import BinomialPowerSums.SeedDualAffine

/-!
# The nonresonant Frobenius solution at a simple zero

The ordinary derivatives of a formal expression t^α f(t) are
controlled by falling powers of the shifted Euler operator. Solving
the shifted coefficient recurrence gives a branch with leading
coefficient one inside any differential field containing t^α.
-/

namespace BinomialPowerSums.SeedDual

open FormalLog PowerSeries
open scoped PowerSeries Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {d : ℕ}

private def shiftedRows {m : ℕ} (P : Fin m → ℂ⟦X⟧) (α : ℂ) (n : ℕ) :=
  (eulerRows P n).comp (Polynomial.X + Polynomial.C α)

private theorem shifted_eval {m : ℕ} (P : Fin m → ℂ⟦X⟧) (α : ℂ) (n : ℕ) (a : ℂ) :
    (shiftedRows P α n).eval a = (eulerRows P n).eval (a+α) := by
  simp [shiftedRows,Polynomial.eval_comp]

private theorem falling_ne (α : ℂ) (h : ∀ k : ℕ, α ≠ k) (d : ℕ) :
    (fallingPolynomial d).eval α ≠ 0 := by
  induction d with
  | zero => simp [fallingPolynomial]
  | succ d ih =>
    rw [fallingPolynomial,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C]
    exact mul_ne_zero (sub_ne_zero.mpr (h d)) ih

private theorem shifted_solution (P : Fin (d+2) → ℂ⟦X⟧) (u : ℂ⟦X⟧)
    (hu : coeff 0 u ≠ 0) (α : ℂ) (hα : ∀ k : ℤ, α ≠ k)
    (he : coeff 0 (P (Fin.last d).castSucc) + coeff 0 u * (α - d) = 0) :
    ∃ y : ℕ → ℂ, y 0 = 1 ∧ RegularSingular.action (shiftedRows (eulerNormal P u) α) y = 0 := by
  let q := shiftedRows (eulerNormal P u) α
  have h0 (n : ℕ) (hn : n < 1) (k : ℕ) (hk : k ≤ n) : (q (n-k)).eval (k:ℂ) = 0 := by
    obtain rfl : n = 0 := by omega
    obtain rfl : k = 0 := by omega
    unfold q
    rw [Nat.sub_zero,shifted_eval,Nat.cast_zero,zero_add,eulerNormal_eval,he,zero_mul]
  have h1 (n : ℕ) (hn : 1 ≤ n) : (q 0).eval (n:ℂ) ≠ 0 := by
    unfold q
    rw [shifted_eval,eulerNormal_eval]
    apply mul_ne_zero
    · rw [show (n:ℂ) + α - d = α - d + n by ring,mul_add,← add_assoc,he,zero_add]
      exact mul_ne_zero hu (Nat.cast_ne_zero.mpr (by omega))
    · apply falling_ne
      intro k hk
      apply hα ((k : ℤ)-n)
      push_cast
      linear_combination hk
  refine ⟨RegularSingular.solve q 1 (fun _ => 1) 0, ?_,
    RegularSingular.action_solve q 1 h0 h1 _ _ (fun _ _ => rfl)⟩
  exact RegularSingular.solve_initial q 1 (fun _ => 1) 0 0

private def factor (α : ℂ) (y : ℕ → ℂ) (k : ℕ) : ℂ⟦X⟧ :=
  mk fun n => (fallingPolynomial k).eval ((n:ℂ)+α) * y n

private theorem coeff_factor (α : ℂ) (y : ℕ → ℂ) (k n : ℕ) :
    coeff n (factor α y k) = (fallingPolynomial k).eval ((n:ℂ)+α) * y n := by
  simp [factor]

private theorem factor_step (α : ℂ) (y : ℕ → ℂ) (k : ℕ) :
    factor α y (k+1) = X * derivative ℂ (factor α y k) + C (α-k) * factor α y k := by
  have he (p : ℂ⟦X⟧) (n : ℕ) : coeff n (X * derivative ℂ p) = (n:ℂ) * coeff n p := by
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply]
    | succ n => simp [coeff_derivative, mul_comm]
  ext n
  rw [map_add,he,coeff_C_mul,coeff_factor,coeff_factor,fallingPolynomial,
    Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  ring

private theorem factor_solution {m : ℕ} (P : Fin m → ℂ⟦X⟧) (α : ℂ) (y : ℕ → ℂ)
    (hy : RegularSingular.action (shiftedRows P α) y = 0) :
    (∑ i, P i * factor α y i.val) = 0 := by
  ext n
  rw [map_sum,map_zero]
  simp_rw [series_coeff_product,coeff_factor]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul,← eulerRows_eval,← shifted_eval]
  exact congrFun hy n

variable {F : Type} [Field F] [Algebra ℂ F] [Differential F]

omit [Algebra ℂ F] in
private theorem derivative_power (t x : F) (ht : t′ = 1) (k : ℕ) :
    t * (t^k * x)′ - (k:F) * (t^k * x) = t^(k+1) * x′ := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Derivation.leibniz,Derivation.leibniz_pow,ht,Nat.succ_sub_one]
    simp only [smul_eq_mul,nsmul_eq_mul,pow_succ,Nat.cast_succ]
    ring

private theorem factor_derivative (ι : ℂ⟦X⟧ →ₐ[ℂ] F)
    (hι : ∀ p : ℂ⟦X⟧, ι (derivative ℂ p) = (ι p)′)
    (α : ℂ) (z : F) (hz : ι X * z′ = algebraMap ℂ F α * z)
    (y : ℕ → ℂ) (k : ℕ) :
    z * ι (factor α y k) = ι X ^ k * Differential.deriv^[k] (z * ι (mk y)) := by
  have ht : (ι X)′ = 1 := by rw [← hι,derivative_X,map_one]
  have hc (c : ℂ) : ι (C c) = algebraMap ℂ F c := by
    simpa [PowerSeries.algebraMap_apply] using ι.commutes c
  induction k with
  | zero => simp [factor,fallingPolynomial]
  | succ k ih =>
    rw [Function.iterate_succ_apply',← derivative_power _ _ ht,← ih,factor_step,map_add,
      map_mul,map_mul,hι,hc,map_sub,map_natCast,Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination -(ι (factor α y k)) * hz

/-- Construct a branch of prescribed nonintegral exponent. Only the
monomial z representing t^α needs to lie in the chosen local field. -/
theorem frobenius (ι : ℂ⟦X⟧ →ₐ[ℂ] F)
    (hι : ∀ p : ℂ⟦X⟧, ι (derivative ℂ p) = (ι p)′)
    (P : Fin (d+2) → ℂ⟦X⟧)
    (h0 : constantCoeff (P (Fin.last (d+1))) = 0)
    (h1 : coeff 1 (P (Fin.last (d+1))) ≠ 0)
    (α : ℂ) (hα : ∀ k : ℤ, α ≠ k)
    (he : coeff 0 (P (Fin.last d).castSucc) + coeff 1 (P (Fin.last (d+1))) * (α - d) = 0)
    (z : F) (hz : ι X * z′ = algebraMap ℂ F α * z) :
    ∃ y : ℂ⟦X⟧, constantCoeff y = 1 ∧
      (∑ i, ι (P i) * Differential.deriv^[i.val] (z * ι y)) = 0 := by
  obtain ⟨u,hu⟩ := X_dvd_iff.mpr h0
  have hc : coeff 1 (P (Fin.last (d+1))) = coeff 0 u := by rw [hu]; simp
  rw [hc] at h1 he
  obtain ⟨y,hy,hsol⟩ := shifted_solution P u h1 α hα he
  refine ⟨mk y,by rw [← coeff_zero_eq_constantCoeff_apply,coeff_mk,hy],?_⟩
  have hne : ι X ≠ 0 := (map_ne_zero_iff ι (injective_taylor ι hι)).mpr X_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero d hne)
  have hh := congrArg (fun p => z * ι p) (factor_solution _ _ _ hsol)
  rw [mul_zero]
  simp only [map_sum,Finset.mul_sum,map_zero,mul_zero] at hh
  rw [Finset.mul_sum,← hh]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht := congrArg ι (eulerNormal_term P u hu j 1)
  simp only [mul_one,map_mul,map_pow] at ht
  rw [map_mul,mul_left_comm z,factor_derivative _ hι _ _ hz,
    ← mul_assoc (ι (eulerNormal P u j)),ht,mul_assoc]

end
end BinomialPowerSums.SeedDual
