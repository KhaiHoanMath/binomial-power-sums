import BinomialPowerSums.HigherFormalLog

/-! # Euler operators on expressions of logarithmic degree at most three

The four coefficients represent `f₀+f₁ log x+f₂ (log x)²+f₃ (log x)³`.
Differentiating the actual Euler symbol gives every correction below.
-/
namespace BinomialPowerSums.FormalLogCube
open PowerSeries Polynomial Finset
noncomputable section
variable {K : Type*} [Field K]

abbrev Quad (K : Type*) [Field K] := Fin 4 → PowerSeries K
def coefficients (p : Quad K) : Fin 4 → ℕ → K := fun i n => PowerSeries.coeff n (p i)
def ofCoefficients (p : Fin 4 → ℕ → K) : Quad K := fun i => PowerSeries.mk (p i)

@[simp] theorem coefficients_ofCoefficients (p : Fin 4 → ℕ → K) :
    coefficients (ofCoefficients p) = p := by
  funext i n
  simp [coefficients, ofCoefficients]

theorem coefficients_injective : Function.Injective (coefficients (K := K)) := by
  intro p q h
  funext i
  ext n
  exact congrFun (congrFun h i) n

def euler (s : PowerSeries K) : PowerSeries K := PowerSeries.X * PowerSeries.derivative K s

@[simp] theorem coeff_euler (s : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (euler s) = (n : K)*PowerSeries.coeff n s := by
  cases n with
  | zero => simp [euler,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [euler,PowerSeries.coeff_derivative,mul_comm]

def theta (p : Quad K) : Quad K :=
  ![euler (p 0)+p 1, euler (p 1)+(2 : K) • p 2, euler (p 2)+(3 : K) • p 3, euler (p 3)]
noncomputable def fallingTheta : ℕ → Quad K → Quad K
  | 0, p => p
  | k+1, p => theta (fallingTheta k p) - (k : K) • fallingTheta k p

theorem fallingTheta_coeff (k n : ℕ) (p : Quad K) :
    PowerSeries.coeff n (fallingTheta k p 0) =
      (FormalLog.fallingPolynomial k).eval (n : K)*PowerSeries.coeff n (p 0) +
        (FormalLog.fallingPolynomial k).derivative.eval (n : K)*PowerSeries.coeff n (p 1) +
        (FormalLog.fallingPolynomial k).derivative.derivative.eval (n : K)*PowerSeries.coeff n (p 2) +
        (FormalLog.fallingPolynomial k).derivative.derivative.derivative.eval (n : K)*PowerSeries.coeff n (p 3) ∧
    PowerSeries.coeff n (fallingTheta k p 1) =
      (FormalLog.fallingPolynomial k).eval (n : K)*PowerSeries.coeff n (p 1) +
        2*(FormalLog.fallingPolynomial k).derivative.eval (n : K)*PowerSeries.coeff n (p 2) +
        3*(FormalLog.fallingPolynomial k).derivative.derivative.eval (n : K)*PowerSeries.coeff n (p 3) ∧
    PowerSeries.coeff n (fallingTheta k p 2) =
      (FormalLog.fallingPolynomial k).eval (n : K)*PowerSeries.coeff n (p 2) +
        3*(FormalLog.fallingPolynomial k).derivative.eval (n : K)*PowerSeries.coeff n (p 3) ∧
    PowerSeries.coeff n (fallingTheta k p 3) =
      (FormalLog.fallingPolynomial k).eval (n : K)*PowerSeries.coeff n (p 3) := by
  induction k with
  | zero => simp [fallingTheta,FormalLog.fallingPolynomial]
  | succ k ih =>
    rcases ih with ⟨h0,h1,h2,h3⟩
    constructor
    · simp [fallingTheta,theta,FormalLog.fallingPolynomial,
        Polynomial.derivative_mul,h0,h1]
      ring
    constructor
    · simp [fallingTheta,theta,FormalLog.fallingPolynomial,
        Polynomial.derivative_mul,h1,h2]
      ring
    constructor
    · simp [fallingTheta,theta,FormalLog.fallingPolynomial,
        Polynomial.derivative_mul,h2,h3]
      ring
    · simp [fallingTheta,theta,FormalLog.fallingPolynomial,
        h3]
      ring

def operator {d : ℕ} (P : Fin (d+1) → Polynomial K) (p : Quad K) : Quad K :=
  fun k => ∑ i, (P i : PowerSeries K)*fallingTheta i.val p k
def rowDerivative (q : ℕ → Polynomial K) (k : ℕ) : ℕ → Polynomial K :=
  fun n => (Polynomial.derivative^[k]) (q n)
def action (q : ℕ → Polynomial K) (u : Fin 4 → ℕ → K) : Fin 4 → ℕ → K :=
  ![RegularSingular.action q (u 0) + RegularSingular.action (rowDerivative q 1) (u 1) +
      RegularSingular.action (rowDerivative q 2) (u 2) +
      RegularSingular.action (rowDerivative q 3) (u 3),
    RegularSingular.action q (u 1) + 2 • RegularSingular.action (rowDerivative q 1) (u 2) +
      3 • RegularSingular.action (rowDerivative q 2) (u 3),
    RegularSingular.action q (u 2) + 3 • RegularSingular.action (rowDerivative q 1) (u 3),
    RegularSingular.action q (u 3)]

private theorem derived_symbol {d : ℕ} (P : Fin (d+1) → Polynomial K)
    (q : ℕ → Polynomial K)
    (hq : ∀ j, q j = ∑ i : Fin (d+1), Polynomial.C ((P i).coeff j)*FormalLog.fallingPolynomial i.val)
    (k j : ℕ) (a : K) :
    (rowDerivative q k j).eval a = ∑ i : Fin (d+1), (P i).coeff j *
      ((Polynomial.derivative^[k]) (FormalLog.fallingPolynomial i.val)).eval a := by
  have hp : (Polynomial.derivative^[k]) (q j) =
      ∑ i : Fin (d+1), Polynomial.C ((P i).coeff j)*
        ((Polynomial.derivative^[k]) (FormalLog.fallingPolynomial i.val)) := by
    rw [hq]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      simp [Function.iterate_succ_apply',Polynomial.derivative_mul]
  simp [rowDerivative,hp,Polynomial.eval_finsetSum]

private theorem summed_symbol {d : ℕ} (P : Fin (d+1) → Polynomial K)
    (q : ℕ → Polynomial K)
    (hq : ∀ j, q j = ∑ i : Fin (d+1), Polynomial.C ((P i).coeff j)*FormalLog.fallingPolynomial i.val)
    (k n : ℕ) (s : PowerSeries K) :
    (∑ i : Fin (d+1), ∑ b : Fin (n+1), (P i).coeff (n-b.val)*
      (((Polynomial.derivative^[k]) (FormalLog.fallingPolynomial i.val)).eval (b.val : K)*
        PowerSeries.coeff b.val s)) =
      RegularSingular.action (rowDerivative q k) (fun b => PowerSeries.coeff b s) n := by
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← derived_symbol P q hq]
  rfl

/-- The four exact coefficient equations of an ordinary Euler operator. -/
theorem operator_coefficients {d : ℕ} (P : Fin (d+1) → Polynomial K)
    (q : ℕ → Polynomial K)
    (hq : ∀ j, q j = ∑ i : Fin (d+1), Polynomial.C ((P i).coeff j)*FormalLog.fallingPolynomial i.val)
    (p : Quad K) : coefficients (operator P p) = action q (coefficients p) := by
  have hs := summed_symbol P q hq
  funext k n
  have h0 := hs 0 n
  have h1 := hs 1 n
  have h2 := hs 2 n
  have h3 := hs 3 n
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at h0 h1 h2 h3
  fin_cases k
  · change PowerSeries.coeff n (∑ i : Fin (d+1),
      (P i : PowerSeries K)*fallingTheta i.val p 0) = _
    rw [map_sum]
    simp_rw [FormalLog.coeff_polynomial_mul,(fallingTheta_coeff _ _ _).1,
      mul_add,Finset.sum_add_distrib]
    rw [h0 (p 0),h1 (p 1),h2 (p 2),h3 (p 3)]
    rfl
  · change PowerSeries.coeff n (∑ i : Fin (d+1),
      (P i : PowerSeries K)*fallingTheta i.val p 1) = _
    rw [map_sum]
    simp_rw [FormalLog.coeff_polynomial_mul,(fallingTheta_coeff _ _ _).2.1,
      mul_add,Finset.sum_add_distrib]
    simp_rw [show ∀ (a b c : K), a*(2*b*c) = 2*(a*(b*c)) by intros; ring,
      show ∀ (a b c : K), a*(3*b*c) = 3*(a*(b*c)) by intros; ring,
      ← Finset.mul_sum]
    rw [h0 (p 1),h1 (p 2),h2 (p 3)]
    simp [action]
    rfl
  · change PowerSeries.coeff n (∑ i : Fin (d+1),
      (P i : PowerSeries K)*fallingTheta i.val p 2) = _
    rw [map_sum]
    simp_rw [FormalLog.coeff_polynomial_mul,(fallingTheta_coeff _ _ _).2.2.1,
      mul_add,Finset.sum_add_distrib]
    simp_rw [show ∀ (a b c : K), a*(3*b*c) = 3*(a*(b*c)) by intros; ring,
      ← Finset.mul_sum]
    rw [h0 (p 2),h1 (p 3)]
    simp [action]
    rfl
  · change PowerSeries.coeff n (∑ i : Fin (d+1),
      (P i : PowerSeries K)*fallingTheta i.val p 3) = _
    rw [map_sum]
    simp_rw [FormalLog.coeff_polynomial_mul,(fallingTheta_coeff _ _ _).2.2.2]
    rw [h0 (p 3)]
    rfl

end
end BinomialPowerSums.FormalLogCube
