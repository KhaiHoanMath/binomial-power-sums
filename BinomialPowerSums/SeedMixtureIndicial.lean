import BinomialPowerSums.GeometricObstructionIndicialSeeds
import BinomialPowerSums.HigherFormalLog

/-!
# Excluding proportional derivatives at arbitrary distances

If the coefficient of the highest derivative of an equation is a unit
at zero, the initial Euler polynomial is a nonzero multiple of a falling
factorial. Its zero at the origin is simple. For both binomial families
the indicial multiplicity is at least two at every exponent ≥ 3.
-/

namespace BinomialPowerSums.SeedMixture

open DifferentialBound Polynomial FormalLog
open scoped PowerSeries
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private def symbol (A : ℚ[X]) (k i : ℕ) : ℚ[X] :=
  C (A.coeff i) * (fallingPolynomial k).comp (X - C (i:ℚ))

private theorem symbol_coeff {d : ℕ} (A : ℚ[X]) (hA : A.natDegree ≤ d)
    (k n : ℕ) (u : ℕ → ℚ) :
    PowerSeries.coeff n ((A : ℚ⟦X⟧) *
      (PowerSeries.X ^ k * (PowerSeries.derivative ℚ)^[k] (PowerSeries.mk u))) =
    ∑ i : Fin (d+1), if i.val ≤ n then
      (symbol A k i.val).eval (n : ℚ) * u (n-i.val) else 0 := by
  have he : (A : ℚ⟦X⟧) =
      ∑ i : Fin (d+1), PowerSeries.C (A.coeff i.val) * PowerSeries.X^i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun i => PowerSeries.C (A.coeff i) * PowerSeries.X^i)]
    have h := congrArg Polynomial.coeToPowerSeries.ringHom
      (A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hA))
    simpa only [map_sum,map_mul,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C,Polynomial.coe_X] using h
  rw [he,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
  by_cases hi : i.val ≤ n
  · have ht := (fallingTheta_coeff k (n-i.val) (PowerSeries.mk u,0)).1
    rw [fallingTheta_taylor] at ht
    simp only [PowerSeries.coeff_mk,map_zero,mul_zero,add_zero,Nat.cast_sub hi] at ht
    rw [if_pos hi,if_pos hi,ht]
    simp [symbol,eval_comp,mul_assoc]
  · simp only [if_neg hi,mul_zero]

private theorem simple_root (l : ℕ) :
    (fallingPolynomial (l+1) : ℚ[X]).eval 0 = 0 ∧
    (fallingPolynomial (l+1) : ℚ[X]).derivative.eval 0 ≠ 0 := by
  induction l with
  | zero => simp [fallingPolynomial]
  | succ l ih =>
    rw [fallingPolynomial]
    simp only [derivative_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,ih.1,
      mul_zero,zero_add,zero_sub]
    exact ⟨trivial,mul_ne_zero (neg_ne_zero.mpr (by positivity)) ih.2⟩

/-- A two-term equation with an ordinary point violates the indicial
multiplicity obstruction. No inequality between the gap and the
differential order is required. -/
theorem no_regular_pair {u : ℕ → ℚ}
    (hind : ∀ {d : ℕ} {Q : Fin (d+1) → ℚ[X]}, EulerEquation Q u → X^2 ∣ Q 0)
    {k l : ℕ} (hkl : k < l) (A B : ℚ[X]) (hA : A.coeff 0 ≠ 0)
    (he : (A : ℚ⟦X⟧) * (PowerSeries.derivative ℚ)^[l] (PowerSeries.mk u) =
      (B : ℚ⟦X⟧) * (PowerSeries.derivative ℚ)^[k] (PowerSeries.mk u)) : False := by
  let T : ℚ[X] := X^(l-k) * B
  let d := max A.natDegree T.natDegree
  let Q (i : Fin (d+1)) := symbol A l i.val - symbol T k i.val
  have h₁ : (A : ℚ⟦X⟧) * (PowerSeries.X^l *
        (PowerSeries.derivative ℚ)^[l] (PowerSeries.mk u)) =
      (T : ℚ⟦X⟧) * (PowerSeries.X^k *
        (PowerSeries.derivative ℚ)^[k] (PowerSeries.mk u)) := by
    rw [mul_left_comm,he]
    unfold T
    rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
    have ht : PowerSeries.X^l = (PowerSeries.X^(l-k) * PowerSeries.X^k : ℚ⟦X⟧) := by
      rw [← pow_add,Nat.sub_add_cancel hkl.le]
    rw [ht]
    ring
  have hQ : EulerEquation Q u := by
    intro n
    have h := congrArg (PowerSeries.coeff n) h₁
    rw [symbol_coeff A (show A.natDegree ≤ d from le_max_left ..),
      symbol_coeff T (show T.natDegree ≤ d from le_max_right ..)] at h
    refine Eq.trans ?_ (sub_eq_zero.mpr h)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ≤ n <;> simp [hi,Q,sub_mul]
  have hT : T.coeff 0 = 0 := by
    rw [show T = X^(l-k)*B from rfl,coeff_X_pow_mul',if_neg (by omega)]
  have h0 : Q 0 = C (A.coeff 0) * fallingPolynomial l := by
    simp [Q,symbol,hT]
  obtain ⟨P,hP⟩ := hind hQ
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  have hd := congrArg (fun R : ℚ[X] => R.derivative.eval 0) (h0.symm.trans hP)
  simp only [sq,derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_add,
    eval_C,eval_X,mul_zero,add_zero] at hd
  exact mul_ne_zero hA (simple_root m).2 hd

end
end BinomialPowerSums.SeedMixture
