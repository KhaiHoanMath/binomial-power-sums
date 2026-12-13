import BinomialPowerSums.FifthFrobeniusBlock
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A nonsingular fundamental matrix at the fifth-power MUM point

The four columns are the constructed logarithmic solution and its first
three formal monodromy variations. Their Euler Wronskian is nonzero in
the actual logarithm field. This follows from the exact value `1296`
after specializing its formal power-series coefficients and logarithm
to zero.
-/

namespace BinomialPowerSums.FifthFrobenius.Fundamental

open Polynomial PowerSeries FormalLogCube PeriodSubquotient
open scoped LaurentSeries PowerSeries
noncomputable section
local notation "E" => QuarticJet.Frobenius.LogField
local notation "L" => LaurentSeries ℂ
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

def columns (j : Fin 4) : Quad ℚ :=
  ![solution,
    ![solution 1+solution 2+solution 3,(2 : ℕ) • solution 2+(3 : ℕ) • solution 3,(3 : ℕ) • solution 3,0],
    ![(2 : ℕ) • solution 2+(6 : ℕ) • solution 3,(6 : ℕ) • solution 3,0,0],
    ![(6 : ℕ) • solution 3,0,0,0]] j

theorem realize_columns (j : Fin 4) :
    realize (columns j) =
      (variation QuarticJet.Frobenius.monodromy)^[j.val] logarithmicSolution := by
  fin_cases j
  all_goals norm_num [columns,Function.iterate_succ_apply',
    variation,logarithmicSolution,realize,
    monodromy_embedQ,QuarticJet.Frobenius.monodromy_logarithm,map_nsmul]
  all_goals simp only [map_ofNat]
  all_goals ring

def logarithmPolynomial (p : Quad ℚ) : Polynomial (PowerSeries ℚ) :=
  Polynomial.C (p 0)+Polynomial.C (p 1)*Polynomial.X+
    Polynomial.C (p 2)*Polynomial.X^2+Polynomial.C (p 3)*Polynomial.X^3

def intoLaurent : PowerSeries ℚ →+* L :=
  PrimeJet.emb.comp (PowerSeries.map (Rat.castHom ℂ))

theorem intoLaurent_injective : Function.Injective intoLaurent :=
  PrimeJet.emb_injective.comp (PowerSeries.map_injective (Rat.castHom ℂ) (Rat.castHom ℂ).injective)

def intoField : Polynomial (PowerSeries ℚ) →+* E :=
  Polynomial.eval₂RingHom embedQ QuarticJet.Frobenius.logarithm

theorem intoField_injective : Function.Injective intoField := by
  have he (p : Polynomial (PowerSeries ℚ)) :
      intoField p = RatFunc.coePolynomial (p.map intoLaurent) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [RatFunc.coePolynomial,map_add,Polynomial.map_add] using congrArg₂ (· + ·) hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [RatFunc.coePolynomial,intoField,QuarticJet.Frobenius.logarithm,intoLaurent,embedQ,
        QuarticJet.Frobenius.embed,QuarticJet.Frobenius.coefficient,
        RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  intro p q hpq
  apply Polynomial.map_injective _ intoLaurent_injective
  apply RatFunc.algebraMap_injective L
  exact (he p).symm.trans (hpq.trans (he q))

theorem intoField_logarithmPolynomial (p : Quad ℚ) :
    intoField (logarithmPolynomial p) = realize p := by
  simp [intoField,logarithmPolynomial,realize]

def specialize : Polynomial (PowerSeries ℚ) →+* ℚ :=
  Polynomial.eval₂RingHom PowerSeries.constantCoeff 0

@[simp] theorem specialize_logarithmPolynomial (p : Quad ℚ) :
    specialize (logarithmPolynomial p) = PowerSeries.constantCoeff (p 0) := by
  simp [specialize,logarithmPolynomial]

theorem solution_constant (j : Fin 4) :
    PowerSeries.constantCoeff (solution j) = if j = 3 then 1 else 0 := by
  have hsolve (b : ℕ → ℚ) : solve b 0 = 0 :=
    RegularSingular.solve_initial FifthLocal.seedRows 1 (fun _ => 0) b (0 : Fin 1)
  fin_cases j <;>
    simp [solution,ofCoefficients,solutionCoefficients,constant,first,second,hsolve,
      PowerSeries.constantCoeff_mk,leading_zero]

def formalMatrix : Matrix (Fin 4) (Fin 4) (Polynomial (PowerSeries ℚ)) :=
  fun i j => logarithmPolynomial ((theta^[i.val]) (columns j))

theorem specialized_matrix : formalMatrix.map specialize =
    (!![0,1,6,6;0,3,6,0;0,6,0,0;6,0,0,0] : Matrix (Fin 4) (Fin 4) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [formalMatrix,Matrix.map_apply,specialize_logarithmPolynomial,columns,theta,
      Function.iterate_succ_apply',euler,solution_constant,PowerSeries.constantCoeff_smul]
  all_goals norm_num [Fin.ext_iff,map_ofNat]

theorem specialized_determinant : specialize formalMatrix.det = 1296 := by
  rw [RingHom.map_det]
  change (formalMatrix.map specialize).det = 1296
  rw [specialized_matrix,Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ,Matrix.det_fin_three,Fin.succAbove,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
  norm_num [Fin.ext_iff,Fin.lt_def,Fin.le_def,Fin.succ,Fin.castSucc,Fin.castAdd,Fin.castLE,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

theorem formal_determinant_ne_zero : formalMatrix.det ≠ 0 := by
  intro hz
  have h := specialized_determinant
  rw [hz,map_zero] at h
  norm_num at h

def matrix : Matrix (Fin 4) (Fin 4) E := fun i j =>
  (QuarticJet.Frobenius.logEuler^[i.val])
    ((variation QuarticJet.Frobenius.monodromy)^[j.val] logarithmicSolution)

theorem formalMatrix_intoField : formalMatrix.map intoField = matrix := by
  ext i j
  change intoField (logarithmPolynomial ((theta^[i.val]) (columns j))) = _
  rw [intoField_logarithmPolynomial]
  have hr (n : ℕ) (p : Quad ℚ) :
      realize ((theta^[n]) p) = (QuarticJet.Frobenius.logEuler^[n]) (realize p) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',realize_theta,ih,Function.iterate_succ_apply']
  rw [hr,realize_columns]
  rfl

/-- The Euler Wronskian of the four actual local solutions is nonzero. -/
theorem determinant_ne_zero : matrix.det ≠ 0 := by
  rw [← formalMatrix_intoField]
  change (intoField.mapMatrix formalMatrix).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero_iff _ intoField_injective).mpr formal_determinant_ne_zero

theorem independent_columns : LinearIndependent E matrix.col :=
  Matrix.linearIndependent_cols_of_det_ne_zero determinant_ne_zero

def ordinaryMatrix : Matrix (Fin 4) (Fin 4) E := fun i j =>
  (QuarticJet.Frobenius.logDerivative^[i.val])
    ((variation QuarticJet.Frobenius.monodromy)^[j.val] logarithmicSolution)

def fallingMatrix : Matrix (Fin 4) (Fin 4) E := fun i j =>
  fallingLog i.val ((variation QuarticJet.Frobenius.monodromy)^[j.val] logarithmicSolution)

private def transition : Matrix (Fin 4) (Fin 4) E :=
  !![1,0,0,0;0,1,0,0;0,-1,1,0;0,2,-3,1]

private theorem transition_determinant : transition.det = 1 := by
  have htri : transition.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> norm_num [transition] at *
  rw [Matrix.det_of_isLowerTriangular _ htri]
  norm_num [transition,Fin.prod_univ_succ]

theorem fallingMatrix_eq : fallingMatrix = transition * matrix := by
  ext i j
  fin_cases i <;>
    norm_num [fallingMatrix,transition,matrix,Matrix.mul_apply,Fin.sum_univ_succ,
      fallingLog,Function.iterate_succ_apply',Derivation.leibniz,smul_eq_mul]
  all_goals ring

theorem falling_determinant : fallingMatrix.det = matrix.det := by
  rw [fallingMatrix_eq,Matrix.det_mul,transition_determinant,one_mul]

theorem fallingMatrix_ordinary : fallingMatrix = fun i j =>
    QuarticJet.Frobenius.coefficient QuarticJet.x^i.val * ordinaryMatrix i j := by
  ext i j
  exact fallingLog_derivative i.val _

/-- The ordinary-derivative Wronskian is nonsingular as well. -/
theorem ordinary_determinant_ne_zero : ordinaryMatrix.det ≠ 0 := by
  have h : fallingMatrix.det ≠ 0 := by rw [falling_determinant]; exact determinant_ne_zero
  rw [fallingMatrix_ordinary] at h
  change (Matrix.of (fun i j => QuarticJet.Frobenius.coefficient QuarticJet.x^i.val *
    ordinaryMatrix i j)).det ≠ 0 at h
  rw [Matrix.det_mul_column] at h
  exact (mul_ne_zero_iff.mp h).2

theorem independent_ordinary_columns : LinearIndependent E ordinaryMatrix.col :=
  Matrix.linearIndependent_cols_of_det_ne_zero ordinary_determinant_ne_zero

end
end BinomialPowerSums.FifthFrobenius.Fundamental
