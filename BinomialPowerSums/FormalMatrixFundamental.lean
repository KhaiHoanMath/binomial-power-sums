import BinomialPowerSums.NilpotentResidueGauge

/-!
# Actual formal fundamental matrices at ordinary and nilpotent singular points

The coefficient construction is realized as an invertible matrix over
power series. At an ordinary point it gives a normalized fundamental
matrix for every system, with no analytic or formal existence premise.
-/

namespace BinomialPowerSums.NilpotentResidueGauge

open Finset
open scoped PowerSeries
noncomputable section

variable {K ι : Type*} [Field K]

/-- Extract one coefficient from every entry. -/
def matrixCoefficient (A : Matrix ι ι K⟦X⟧) (n : ℕ) : Matrix ι ι K :=
  A.map (PowerSeries.coeff n)

@[simp] theorem matrixCoefficient_apply (A : Matrix ι ι K⟦X⟧)
    (n : ℕ) (i j : ι) : matrixCoefficient A n i j = PowerSeries.coeff n (A i j) := rfl

theorem matrixCoefficient_zero (A : Matrix ι ι K⟦X⟧) :
    matrixCoefficient A 0 = A.map PowerSeries.constantCoeff := by
  ext i j
  exact PowerSeries.coeff_zero_eq_constantCoeff_apply _

theorem matrixCoefficient_ext {A B : Matrix ι ι K⟦X⟧}
    (h : ∀ n, matrixCoefficient A n = matrixCoefficient B n) : A = B := by
  funext i j
  apply PowerSeries.ext
  intro n
  exact congrFun (congrFun (h n) i) j

theorem matrixCoefficient_mul [Fintype ι] (A B : Matrix ι ι K⟦X⟧) (n : ℕ) :
    matrixCoefficient (A*B) n =
      ∑ j : Fin (n+1), matrixCoefficient A (n-j.val) * matrixCoefficient B j.val := by
  ext i k
  simp only [matrixCoefficient_apply,Matrix.mul_apply,map_sum,PowerSeries.coeff_mul,
    Matrix.sum_apply]
  rw [Finset.sum_comm,← Finset.Nat.sum_antidiagonal_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← Fin.sum_univ_eq_sum_range]
  rfl

theorem matrixCoefficient_mul_constant [Fintype ι] (A : Matrix ι ι K⟦X⟧)
    (N : Matrix ι ι K) (n : ℕ) :
    matrixCoefficient (A*N.map PowerSeries.C) n = matrixCoefficient A n * N := by
  ext i j
  simp only [matrixCoefficient_apply,Matrix.mul_apply,Matrix.map_apply,map_sum,
    PowerSeries.coeff_mul_C]

theorem matrixCoefficient_sub (A B : Matrix ι ι K⟦X⟧) (n : ℕ) :
    matrixCoefficient (A-B) n = matrixCoefficient A n-matrixCoefficient B n := by
  ext i j
  exact map_sub (PowerSeries.coeff n) _ _

/-- Entrywise Euler differentiation. -/
def eulerMatrix (A : Matrix ι ι K⟦X⟧) : Matrix ι ι K⟦X⟧ :=
  fun i j => PowerSeries.X * PowerSeries.derivative K (A i j)

theorem matrixCoefficient_euler (A : Matrix ι ι K⟦X⟧) (n : ℕ) :
    matrixCoefficient (eulerMatrix A) n = (n : K) • matrixCoefficient A n := by
  ext i j
  cases n with
  | zero => simp [matrixCoefficient,eulerMatrix]
  | succ n =>
    simp only [matrixCoefficient_apply,eulerMatrix,PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative,Matrix.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_comm _ _

variable [CharZero K] [Fintype ι] [DecidableEq ι]

/-- The normalized formal gauge of a system with nilpotent residue. -/
def gauge (A : Matrix ι ι K⟦X⟧) (hA : IsNilpotent (A.map PowerSeries.constantCoeff)) :
    Matrix ι ι K⟦X⟧ := fun i j => PowerSeries.mk
      (fun n => coefficients (K := K) (matrixCoefficient A)
        (by rwa [matrixCoefficient_zero]) n i j)

theorem matrixCoefficient_gauge (A : Matrix ι ι K⟦X⟧)
    (hA : IsNilpotent (A.map PowerSeries.constantCoeff)) (n : ℕ) :
    matrixCoefficient (gauge A hA) n =
      coefficients (K := K) (matrixCoefficient A) (by rwa [matrixCoefficient_zero]) n := by
  ext i j
  simp only [matrixCoefficient_apply,gauge,PowerSeries.coeff_mk]

theorem gauge_constant (A : Matrix ι ι K⟦X⟧)
    (hA : IsNilpotent (A.map PowerSeries.constantCoeff)) :
    (gauge A hA).map PowerSeries.constantCoeff = 1 := by
  rw [← matrixCoefficient_zero,matrixCoefficient_gauge,coefficients_zero]

/-- The constructed gauge satisfies the original matrix differential equation. -/
theorem gauge_equation (A : Matrix ι ι K⟦X⟧)
    (hA : IsNilpotent (A.map PowerSeries.constantCoeff)) :
    eulerMatrix (gauge A hA) =
      A*gauge A hA-gauge A hA*(A.map PowerSeries.constantCoeff).map PowerSeries.C := by
  apply matrixCoefficient_ext
  intro n
  rw [matrixCoefficient_euler,matrixCoefficient_sub,matrixCoefficient_mul,
    matrixCoefficient_mul_constant,matrixCoefficient_gauge]
  simp_rw [matrixCoefficient_gauge]
  simpa only [matrixCoefficient_zero] using
    (coefficients_equation (K := K) (matrixCoefficient A)
      (show IsNilpotent (matrixCoefficient A 0) by rwa [matrixCoefficient_zero]) n)

/-- The determinant is a unit because its constant coefficient equals one. -/
theorem gauge_isUnit (A : Matrix ι ι K⟦X⟧)
    (hA : IsNilpotent (A.map PowerSeries.constantCoeff)) : IsUnit (gauge A hA) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det]
  change IsUnit (((gauge A hA).map PowerSeries.constantCoeff).det)
  rw [gauge_constant,Matrix.det_one]
  exact isUnit_one

/-- The actual invertible normalized formal gauge. -/
def gaugeUnit (A : Matrix ι ι K⟦X⟧)
    (hA : IsNilpotent (A.map PowerSeries.constantCoeff)) : (Matrix ι ι K⟦X⟧)ˣ :=
  (gauge_isUnit A hA).unit

@[simp] theorem gaugeUnit_val (A : Matrix ι ι K⟦X⟧)
    (hA : IsNilpotent (A.map PowerSeries.constantCoeff)) :
    (gaugeUnit A hA : Matrix ι ι K⟦X⟧) = gauge A hA :=
  (gauge_isUnit A hA).unit_spec

private def ordinaryEulerSystem (B : Matrix ι ι K⟦X⟧) : Matrix ι ι K⟦X⟧ :=
  fun i j => PowerSeries.X * B i j

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
private theorem ordinaryEulerSystem_constant (B : Matrix ι ι K⟦X⟧) :
    (ordinaryEulerSystem B).map PowerSeries.constantCoeff = 0 := by
  ext i j
  simp [ordinaryEulerSystem]

omit [CharZero K] in
private theorem ordinaryEulerSystem_nilpotent (B : Matrix ι ι K⟦X⟧) :
    IsNilpotent ((ordinaryEulerSystem B).map PowerSeries.constantCoeff) := by
  rw [ordinaryEulerSystem_constant]
  exact ⟨1,pow_one 0⟩

/-- A fundamental matrix for every ordinary-point system, normalized to the identity. -/
def ordinaryFundamental (B : Matrix ι ι K⟦X⟧) : (Matrix ι ι K⟦X⟧)ˣ :=
  gaugeUnit (ordinaryEulerSystem B) (ordinaryEulerSystem_nilpotent B)

theorem ordinaryFundamental_constant (B : Matrix ι ι K⟦X⟧) :
    (ordinaryFundamental B : Matrix ι ι K⟦X⟧).map PowerSeries.constantCoeff = 1 := by
  rw [ordinaryFundamental,gaugeUnit_val,gauge_constant]

/-- Entrywise ordinary differentiation of the constructed fundamental matrix. -/
theorem ordinaryFundamental_derivative (B : Matrix ι ι K⟦X⟧) :
    (fun i j => PowerSeries.derivative K ((ordinaryFundamental B : Matrix ι ι K⟦X⟧) i j)) =
      B*(ordinaryFundamental B : Matrix ι ι K⟦X⟧) := by
  rw [ordinaryFundamental,gaugeUnit_val]
  funext i j
  have h := congrFun (congrFun
    (gauge_equation (ordinaryEulerSystem B) (ordinaryEulerSystem_nilpotent B)) i) j
  rw [ordinaryEulerSystem_constant] at h
  simp only [Matrix.map_zero,map_zero,mul_zero,sub_zero] at h
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := K))
  change PowerSeries.X * PowerSeries.derivative K
      (gauge (ordinaryEulerSystem B) (ordinaryEulerSystem_nilpotent B) i j) = _ at h
  rw [h]
  simp only [Matrix.mul_apply,ordinaryEulerSystem,mul_assoc,Finset.mul_sum]

end
end BinomialPowerSums.NilpotentResidueGauge
