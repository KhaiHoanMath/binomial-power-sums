import BinomialPowerSums.QuarticOrthogonalForm
import BinomialPowerSums.QuarticSolutionField

/-!
# The nondegenerate symmetric Gram matrix of the actual quartic solutions

The rational concomitant has complex constant values on the constructed
three-element horizontal basis. Its Gram matrix is nondegenerate because
both the concomitant and the actual fundamental matrix are nondegenerate.
-/

namespace BinomialPowerSums.QuarticOrthogonal.Solutions

open ThirdConcomitant RelativePeriodAlgebra PeriodSubquotient
open scoped Differential RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter FifthComplex.rationalAlgebra
attribute [local instance] FifthComplex.parameter FifthComplex.rationalDifferentialAlgebra
attribute [local instance] FifthComplex.logarithmAlgebra FifthComplex.rationalLogarithmTower
attribute [local instance] FifthComplex.laurentLogarithmTower FifthComplex.logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false

abbrev K := FifthComplex.K
abbrev L := FifthComplex.L
abbrev E := FifthComplex.E

local instance quarticGramLaurentDifferential : Differential L := ⟨CompanionJets.laurentD⟩
local instance quarticGramLogDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance quarticGramLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : DifferentialAlgebra QK E where
  deriv_algebraMap a := by
    change QuarticJet.Frobenius.logDerivative
      (QuarticJet.Frobenius.coefficient (QuarticJet.Frobenius.baseMap a)) =
      QuarticJet.Frobenius.coefficient
        (QuarticJet.Frobenius.baseMap (rationalParameter.deriv a))
    rw [QuarticJet.Frobenius.logDerivative,FormalLog.derivative_coefficient]
    exact congrArg QuarticJet.Frobenius.coefficient
      (QuarticJet.Frobenius.baseMap_derivative a)

def ScalarSolution (y : E) : Prop := equation (extendedOperator E) y = 0
def pair (y z : E) : E := extendedPairing E (jet y) (jet z)

theorem pair_constant {y z : E} (hy : ScalarSolution y) (hz : ScalarSolution z) :
    ∃ c : ℂ, pair y z = algebraMap ℂ E c :=
  FormalLog.Constants.logarithm_constants _ (horizontal E hy hz)

def originSolution (i : Fin 3) : E :=
  (variation QuarticJet.Frobenius.monodromy)^[i.val]
    QuarticJet.Frobenius.logarithmicSolution

private theorem equation_sub (y z : E) :
    equation (extendedOperator E) (y-z) =
      equation (extendedOperator E) y-equation (extendedOperator E) z := by
  simp only [equation,map_sub]
  ring

private theorem equation_turn (y : E) :
    equation (extendedOperator E) (QuarticJet.Frobenius.monodromy y) =
      QuarticJet.Frobenius.monodromy (equation (extendedOperator E) y) := by
  have hc (a : QK) : QuarticJet.Frobenius.monodromy (algebraMap QK E a) =
      algebraMap QK E a := QuarticJet.Frobenius.monodromy.commutes a
  have hd (a : E) : (QuarticJet.Frobenius.monodromy a)′ =
      QuarticJet.Frobenius.monodromy a′ := QuarticJet.Frobenius.monodromy_differential a
  simp [equation,extendedOperator,hd,hc]

theorem originSolution_equation (i : Fin 3) : ScalarSolution (originSolution i) := by
  have hzero : ScalarSolution QuarticJet.Frobenius.logarithmicSolution := by
    have hd (a : E) : a′ = QuarticJet.Frobenius.logDerivative a := rfl
    have he := (QuarticJet.Frobenius.rationalOperator_action
      QuarticJet.Frobenius.logarithmicSolution).trans
        QuarticJet.Frobenius.logarithmicSolution_equation
    simpa [ScalarSolution,equation,extendedOperator,Fin.sum_univ_succ,
      Function.iterate_succ_apply',add_assoc,hd] using he
  have hn (n : ℕ) : ScalarSolution
      ((variation QuarticJet.Frobenius.monodromy)^[n]
        QuarticJet.Frobenius.logarithmicSolution) := by
    induction n with
    | zero => exact hzero
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      unfold ScalarSolution at ih ⊢
      rw [variation,equation_sub,equation_turn,ih,map_zero,sub_self]
  exact hn i.val

theorem ordinary_column_jet (i : Fin 3) :
    QuarticSolutionField.ambientMatrix.col i = jet (originSolution i) := by
  funext j
  change Connection.extendFunctional QuarticComplex.rationalBasis
    (QuarticComplex.rationalFunctionals i) (Pi.single j 1) = _
  rw [Connection.extendFunctional_single,QuarticComplex.rationalBasis_monomial,
    FrobeniusVariations.solution_monomial (QuarticComplex.rationalFunctionals_solution i),
    QuarticComplex.rationalFunctionals_value]
  fin_cases j <;> rfl

def fieldGram : Matrix (Fin 3) (Fin 3) E :=
  fun i j => pair (originSolution i) (originSolution j)

theorem origin_pair_constant (i j : Fin 3) :
    ∃ c : ℂ, pair (originSolution i) (originSolution j) = algebraMap ℂ E c :=
  pair_constant (originSolution_equation i) (originSolution_equation j)

def complexGram : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => Classical.choose (origin_pair_constant i j)

@[simp] theorem complexGram_entry (i j : Fin 3) :
    algebraMap ℂ E (complexGram i j) = fieldGram i j :=
  (Classical.choose_spec (origin_pair_constant i j)).symm

theorem complexGram_map : complexGram.map (algebraMap ℂ E) = fieldGram := by
  ext i j
  exact complexGram_entry i j

theorem fieldGram_factor : fieldGram =
    QuarticSolutionField.ambientMatrix.transpose *
      (extendedPairing E).toMatrix' * QuarticSolutionField.ambientMatrix := by
  ext i j
  rw [← Matrix.toBilin'_single
    (QuarticSolutionField.ambientMatrix.transpose *
      (extendedPairing E).toMatrix' * QuarticSolutionField.ambientMatrix) i j,
    ← Matrix.toBilin'_comp,Matrix.toBilin'_toMatrix']
  change extendedPairing E (jet (originSolution i)) (jet (originSolution j)) =
    extendedPairing E
      (QuarticSolutionField.ambientMatrix.toLin' (Pi.single i 1))
      (QuarticSolutionField.ambientMatrix.toLin' (Pi.single j 1))
  rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.mulVec_single_one,
    Matrix.mulVec_single_one,ordinary_column_jet,ordinary_column_jet]

theorem fieldGram_determinant_ne_zero : fieldGram.det ≠ 0 := by
  have hA := QuarticSolutionField.ambientMatrix_determinant_ne_zero
  have hB : (extendedPairing E).toMatrix'.det ≠ 0 :=
    Matrix.nondegenerate_iff_det_ne_zero.mp (extendedPairing_nondegenerate E).toMatrix'
  rw [fieldGram_factor,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hA hB) hA

theorem complexGram_determinant_ne_zero : complexGram.det ≠ 0 := by
  intro hz
  apply fieldGram_determinant_ne_zero
  rw [← complexGram_map]
  change ((algebraMap ℂ E).mapMatrix complexGram).det = 0
  rw [← RingHom.map_det,hz,map_zero]

theorem complexGram_nondegenerate : complexGram.toBilin'.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
    complexGram_determinant_ne_zero

theorem complexGram_symmetric (i j : Fin 3) : complexGram i j = complexGram j i := by
  apply (algebraMap ℂ E).injective
  rw [complexGram_entry,complexGram_entry]
  exact extendedPairing_symmetric E _ _

end
end BinomialPowerSums.QuarticOrthogonal.Solutions
