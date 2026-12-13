import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic
import BinomialPowerSums.HigherRegularSingular

/-!
# Euler differentiation of formal expressions with one logarithm

The pair `(f,g)` represents `f+g log x`, with `f,g` formal Taylor series.
Euler differentiation sends it to `(x f'+g,x g')`. Polynomial evaluation
therefore gives exactly the usual derivative-of-the-Euler-symbol term.
All statements below are coefficient identities of actual power series.
-/

namespace BinomialPowerSums.FormalLog

open PowerSeries Polynomial Finset
noncomputable section

variable {K : Type*} [Field K]

abbrev Pair (K : Type*) [Field K] := PowerSeries K × PowerSeries K

/-- The faithful Taylor-coefficient representation of a formal logarithmic
expression. -/
def coefficients (p : Pair K) : (ℕ → K) × (ℕ → K) :=
  (fun n => PowerSeries.coeff n p.1, fun n => PowerSeries.coeff n p.2)

def ofCoefficients (p : (ℕ → K) × (ℕ → K)) : Pair K :=
  (PowerSeries.mk p.1,PowerSeries.mk p.2)

@[simp] theorem coefficients_ofCoefficients (p : (ℕ → K) × (ℕ → K)) :
    coefficients (ofCoefficients p) = p := by
  ext n <;> simp [coefficients, ofCoefficients]

@[simp] theorem ofCoefficients_coefficients (p : Pair K) :
    ofCoefficients (coefficients p) = p := by
  apply Prod.ext <;> ext n <;> simp [coefficients, ofCoefficients]

theorem coefficients_injective : Function.Injective (coefficients (K := K)) :=
  Function.LeftInverse.injective ofCoefficients_coefficients

/-- Euler differentiation with `θ(log x)=1`. -/
def theta (p : Pair K) : Pair K :=
  (PowerSeries.X * PowerSeries.derivative K p.1+p.2,
    PowerSeries.X * PowerSeries.derivative K p.2)

private theorem coeff_euler (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative K f) =
      (n : K)*PowerSeries.coeff n f := by
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [PowerSeries.coeff_derivative, mul_comm]

@[simp] theorem theta_fst (p : Pair K) (n : ℕ) :
    PowerSeries.coeff n (theta p).1 =
      (n : K)*PowerSeries.coeff n p.1+PowerSeries.coeff n p.2 := by
  simp [theta, coeff_euler]

@[simp] theorem theta_snd (p : Pair K) (n : ℕ) :
    PowerSeries.coeff n (theta p).2 = (n : K)*PowerSeries.coeff n p.2 := by
  simp [theta, coeff_euler]

/-- Falling powers of the Euler derivation. -/
noncomputable def fallingTheta : ℕ → Pair K → Pair K
  | 0, p => p
  | k+1, p => theta (fallingTheta k p) - (k : K) • fallingTheta k p

/-- Falling-factorial polynomials, in the same composition order. -/
noncomputable def fallingPolynomial : ℕ → Polynomial K
  | 0 => 1
  | k+1 => (Polynomial.X-Polynomial.C (k : K))*fallingPolynomial k

/-- The complete coefficient formula, including the logarithmic correction. -/
theorem fallingTheta_coeff (k n : ℕ) (p : Pair K) :
    PowerSeries.coeff n (fallingTheta k p).1 =
      (fallingPolynomial k).eval (n : K)*PowerSeries.coeff n p.1 +
        (fallingPolynomial k).derivative.eval (n : K)*PowerSeries.coeff n p.2 ∧
    PowerSeries.coeff n (fallingTheta k p).2 =
      (fallingPolynomial k).eval (n : K)*PowerSeries.coeff n p.2 := by
  induction k with
  | zero => simp [fallingTheta, fallingPolynomial]
  | succ k ih =>
    rcases ih with ⟨h1,h2⟩
    constructor <;>
      simp [fallingTheta, fallingPolynomial, h1, h2, Polynomial.derivative_mul,
        sub_mul, mul_add] <;> ring

theorem coeff_polynomial_mul (P : Polynomial K) (u : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n ((P : PowerSeries K)*u) =
      ∑ k : Fin (n+1), P.coeff (n-k.val)*PowerSeries.coeff k.val u := by
  rw [mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_comm]

/-- A finite ordinary Euler operator, written in falling-Euler normal form. -/
def operator {d : ℕ} (P : Fin (d+1) → Polynomial K) (p : Pair K) : Pair K :=
  (∑ i, (P i : PowerSeries K)*(fallingTheta i.val p).1,
    ∑ i, (P i : PowerSeries K)*(fallingTheta i.val p).2)

/-- The coefficient equations of a finite Euler operator, including its
action on the coefficient of the logarithm. -/
theorem operator_coefficients {d : ℕ} (P : Fin (d+1) → Polynomial K)
    (q : ℕ → Polynomial K)
    (hq : ∀ j, q j = ∑ i : Fin (d+1), Polynomial.C ((P i).coeff j)*fallingPolynomial i.val)
    (p : Pair K) :
    coefficients (operator P p) = RegularSingular.logAction q (coefficients p) := by
  have he (j : ℕ) (a : K) : (q j).eval a =
      ∑ i : Fin (d+1), (P i).coeff j*(fallingPolynomial i.val).eval a := by
    rw [hq]
    simp [Polynomial.eval_finsetSum]
  have hd (j : ℕ) (a : K) : (q j).derivative.eval a =
      ∑ i : Fin (d+1), (P i).coeff j*(fallingPolynomial i.val).derivative.eval a := by
    rw [hq]
    simp [Polynomial.derivative_mul, Polynomial.eval_finsetSum]
  apply Prod.ext
  · funext n
    change PowerSeries.coeff n (∑ i : Fin (d+1),
        (P i : PowerSeries K)*(fallingTheta i.val p).1) = _
    rw [map_sum]
    simp_rw [coeff_polynomial_mul, (fallingTheta_coeff _ _ _).1,
      mul_add, Finset.sum_add_distrib]
    change _ = RegularSingular.action q (fun k => PowerSeries.coeff k p.1) n +
      RegularSingular.logCorrection q (fun k => PowerSeries.coeff k p.2) n
    congr 1
    · rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, ← he]
      rfl
    · rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, ← hd]
      rfl
  · funext n
    change PowerSeries.coeff n (∑ i : Fin (d+1),
        (P i : PowerSeries K)*(fallingTheta i.val p).2) = _
    rw [map_sum]
    simp_rw [coeff_polynomial_mul, (fallingTheta_coeff _ _ _).2]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← he]
    rfl

/-- On Taylor expressions, falling Euler powers are exactly `x^k D^k`. -/
theorem fallingTheta_taylor (k : ℕ) (f : PowerSeries K) :
    fallingTheta k (f,0) =
      (PowerSeries.X^k*((PowerSeries.derivative K)^[k]) f,0) := by
  induction k with
  | zero => simp [fallingTheta]
  | succ k ih =>
    rw [fallingTheta, ih]
    apply Prod.ext
    · change PowerSeries.X * PowerSeries.derivative K
          (PowerSeries.X^k*((PowerSeries.derivative K)^[k]) f) + 0 -
            (k : K) • (PowerSeries.X^k*((PowerSeries.derivative K)^[k]) f) = _
      rw [Derivation.leibniz, PowerSeries.derivative_pow]
      simp only [PowerSeries.derivative_X, mul_one, smul_eq_mul, PowerSeries.smul_eq_C_mul,
        Function.iterate_succ_apply']
      cases k with
      | zero => simp
      | succ k => simp [pow_succ, Nat.cast_add, Nat.cast_one]; ring
    · simp [theta]

end
end BinomialPowerSums.FormalLog
