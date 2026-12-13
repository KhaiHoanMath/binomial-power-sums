import BinomialPowerSums.FifthLocalOperator
import BinomialPowerSums.FifthExplicitRecurrence

/-!
# The conifold equation is the equation of the fifth-power seed

The exact telescoping certificate from `FifthExplicitRecurrence` is used
here to identify the operator of `FifthLocalOperator` with an actual
annihilator of `∑ₙ (∑ₖ binom(n,k)^5) z^n`. The first five coefficient
equations are checked exactly; the certificate gives every subsequent one.
-/

namespace BinomialPowerSums.FifthLocal

open Polynomial RegularSingular Finset
noncomputable section

/-- Euler rows at the original Taylor point `z=0`. -/
def seedRows : ℕ → Polynomial ℚ
  | 0 => 49*X^4
  | 1 => -1085*X^4-2002*X^3-1638*X^2-637*X-98
  | 2 => -16105*X^4-68044*X^3-102261*X^2-66094*X-15736
  | 3 => 21000*X^4+68712*X^3+72568*X^2+30072*X+3808
  | 4 => -7440*X^4-20256*X^3-23024*X^2-12896*X-2944
  | 5 => 512*(X+1)^4
  | _ => 0

theorem seedRows_eq_zero_of_ge {n : ℕ} (hn : 6 ≤ n) : seedRows n = 0 := by
  obtain ⟨n,rfl⟩ : ∃ k, n = k+6 := ⟨n-6,by omega⟩
  rfl

theorem seedRows_eval (j : Fin 6) (a : ℚ) :
    (seedRows j.val).eval a = FifthExplicit.thetaCoeff j a := by
  fin_cases j <;> simp [seedRows,FifthExplicit.thetaCoeff]

/-- The ordinary fifth-power seed, without any analytic continuation
or solution-field assumption. -/
def fifthSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (ordinary 5 n : ℚ)

theorem seed_coefficient_equation : action seedRows (fun n => (ordinary 5 n : ℚ)) = 0 := by
  funext n
  rw [action_finite seedRows 6 (fun j hj => seedRows_eq_zero_of_ge hj)]
  change (∑ j : Fin 6, if j.val ≤ n then
    (seedRows j.val).eval ((n-j.val : ℕ) : ℚ)*(ordinary 5 (n-j.val) : ℚ) else 0) = 0
  by_cases hn : 5 ≤ n
  · obtain ⟨n,rfl⟩ : ∃ k, n = k+5 := ⟨n-5,by omega⟩
    have hh := FifthExplicit.recurrence 0 (by decide) n
    simp only [Companions.ordinaryCompanion_zero] at hh
    convert hh using 1
    simp [Fin.sum_univ_succ,seedRows,FifthExplicit.thetaCoeff,Nat.cast_add]
    ring
  · have hn' : n < 5 := Nat.lt_of_not_ge hn
    interval_cases n <;>
      norm_num [Fin.sum_univ_succ,seedRows,ordinary,Finset.sum_range_succ,Nat.choose]

/-- Coefficients in the falling-Euler basis at `z=0`. -/
def seedFallingCoefficients : Fin 5 → Polynomial ℚ :=
  ![2*X*(256*X^4-1472*X^3+1904*X^2-7868*X-49),
    7680*X^5-63616*X^4+192352*X^3-252504*X^2-5362*X+49,
    12800*X^5-135872*X^4+425704*X^3-419128*X^2-15239*X+343,
    2*(4*X-7)*(640*X^4-6992*X^3+12103*X^2+596*X-21),
    (4*X-7)^2*(32*X-1)*(X^2-11*X-1)]

theorem seed_falling_to_ordinary (i : Fin 5) :
    seedFallingCoefficients i*X^i.val = ordinaryPolynomials i := by
  fin_cases i <;> simp [seedFallingCoefficients,ordinaryPolynomials] <;> ring

private theorem seed_symbol_polynomial (a : ℚ) :
    (∑ j : Fin 6, X^j.val*C ((seedRows j.val).eval a) : Polynomial ℚ) =
      ∑ i : Fin 5, seedFallingCoefficients i*C (falling a i) := by
  simp [Fin.sum_univ_succ, seedRows, seedFallingCoefficients, falling, Polynomial.C_ofNat]
  ring

private theorem seed_symbol_coeff (j : ℕ) (a : ℚ) :
    (seedRows j).eval a = ∑ i : Fin 5, (seedFallingCoefficients i).coeff j*falling a i := by
  have hh := congrArg (fun p : Polynomial ℚ => p.coeff j) (seed_symbol_polynomial a)
  simp only [finsetSum_coeff, coeff_mul_C] at hh
  rw [← hh]
  by_cases hj : j < 6
  · rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin 6)]
    · simp
    · intro b _ hb
      have he : j ≠ b.val := by intro h; apply hb; exact Fin.ext h.symm
      simp [coeff_X_pow, he]
    · simp
  · rw [seedRows_eq_zero_of_ge (Nat.le_of_not_gt hj), eval_zero]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have he : j ≠ b.val := by omega
    simp [coeff_X_pow, he]

theorem seed_rows_polynomial (j : ℕ) :
    seedRows j = ∑ i : Fin 5,
      C ((seedFallingCoefficients i).coeff j)*FormalLog.fallingPolynomial i.val := by
  apply Polynomial.funext
  intro a
  simpa [falling_eval, Polynomial.eval_finsetSum] using seed_symbol_coeff j a

/-- An unconditional, explicit formal differential equation for `F₅`. -/
theorem fifth_seed_euler_equation :
    FormalLog.operator seedFallingCoefficients (fifthSeries,0) = 0 := by
  apply FormalLog.coefficients_injective
  rw [FormalLog.operator_coefficients seedFallingCoefficients seedRows seed_rows_polynomial]
  have hc : FormalLog.coefficients (fifthSeries,0) =
      ((fun n => (ordinary 5 n : ℚ)),0) := by
    ext n <;> simp [FormalLog.coefficients,fifthSeries]
  rw [hc]
  ext n <;> simp [RegularSingular.logAction,seed_coefficient_equation,FormalLog.coefficients]

/-- The same certified equation in ordinary-derivative form. These are the
coefficient polynomials used by the conifold coordinate-change theorem. -/
theorem fifth_seed_ordinary_equation :
    (∑ i : Fin 5, (ordinaryPolynomials (K := ℚ) i : PowerSeries ℚ)*
      ((PowerSeries.derivative ℚ)^[i.val]) fifthSeries) = 0 := by
  have hh := congrArg Prod.fst fifth_seed_euler_equation
  change (∑ i : Fin 5, (seedFallingCoefficients i : PowerSeries ℚ)*
    (FormalLog.fallingTheta i.val (fifthSeries,0)).1) = 0 at hh
  simp_rw [FormalLog.fallingTheta_taylor] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← Polynomial.coe_X, ← Polynomial.coe_pow,
    ← Polynomial.coe_mul, seed_falling_to_ordinary]

end
end BinomialPowerSums.FifthLocal
