import BinomialPowerSums.ThirdOrderAffineContinuation
import BinomialPowerSums.QuarticCompanionEquationContinuation
import BinomialPowerSums.QuarticOrthogonalSolutions

/-!
# The actual augmented quartic system at the origin

The complete homogeneous quartic fundamental matrix and the first three
ordinary derivatives of the actual first companion form an invertible
rank-four fundamental matrix. Its fourth column has the explicit
polynomial forcing certified by the companion recurrence.
-/

namespace BinomialPowerSums.QuarticCompanionAffine

open ThirdConcomitant DifferentialMatrix FifthComplex
open scoped Differential Matrix RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] RelativePeriodAlgebra.rationalParameter
attribute [local instance] FifthComplex.rationalAlgebra FifthComplex.parameter
attribute [local instance] FifthComplex.rationalDifferentialAlgebra
attribute [local instance] FifthComplex.logarithmAlgebra FifthComplex.rationalLogarithmTower
attribute [local instance] FifthComplex.laurentLogarithmTower FifthComplex.logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false

local instance originCompanionLaurentDifferential : Differential L := ⟨CompanionJets.laurentD⟩
local instance originCompanionLogDifferential : Differential E :=
  ⟨QuarticJet.Frobenius.logDerivative⟩
local instance originCompanionLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- Ordinary-derivative coefficients of the quartic seed operator. -/
def scalarCoefficients : Fin 4 → K := QuarticOrthogonal.coefficients RatFunc.X

/-- The homogeneous first-order system of the quartic scalar equation. -/
def systemMatrix : Matrix (Fin 3) (Fin 3) K := ThirdOrderAffine.system scalarCoefficients

/-- The forcing column of the actual first quartic companion. -/
def forcingColumn : Matrix (Fin 3) (Fin 1) K :=
  fun i _ => ThirdOrderAffine.forcing scalarCoefficients (forcingPolynomial 1) i

abbrev Index := Fin 3 ⊕ Fin 1

/-- The common rational rank-four system for the actual companion. -/
def augmentedMatrix : Matrix Index Index K :=
  Matrix.fromBlocks systemMatrix forcingColumn 0 0

theorem index_card : Fintype.card Index = 4 := by decide

theorem scalarCoefficients_rational (i : Fin 4) :
    scalarCoefficients i = algebraMap QK K (QuarticJet.Frobenius.rationalOperator i) := by
  have hx : algebraMap QK K (RatFunc.X : QK) = (RatFunc.X : K) := by
    change PrincipalAnnihilator.ofRational (algebraMap (Polynomial ℚ) QK Polynomial.X) = _
    rw [PrincipalAnnihilator.ofRational_poly]
    simp
  rw [QuarticOrthogonal.operator_as_values]
  fin_cases i <;> simp [scalarCoefficients, QuarticOrthogonal.coefficients, hx, map_ofNat]

theorem scalarCoefficients_leading_ne_zero : scalarCoefficients 3 ≠ 0 := by
  rw [scalarCoefficients_rational]
  exact (map_ne_zero_iff _ (algebraMap QK K).injective).mpr
    QuarticJet.Frobenius.rationalOperator_leading_ne_zero

theorem scalarCoefficients_origin :
    (fun i => algebraMap K E (scalarCoefficients i)) = QuarticOrthogonal.extendedOperator E := by
  funext i
  rw [scalarCoefficients_rational, ← IsScalarTower.algebraMap_apply QK K E]
  rfl

theorem systemMatrix_origin :
    systemMatrix.map (algebraMap K E) =
      ThirdOrderAffine.system (QuarticOrthogonal.extendedOperator E) := by
  rw [systemMatrix, ThirdOrderAffine.system_map, scalarCoefficients_origin]

/-- The complete actual homogeneous origin matrix, viewed as a unit. -/
def homogeneousOriginUnit : (Matrix (Fin 3) (Fin 3) E)ˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero QuarticSolutionField.ambientMatrix
    QuarticSolutionField.ambientMatrix_determinant_ne_zero

theorem homogeneousOrigin_equation :
    derivative (homogeneousOriginUnit : Matrix (Fin 3) (Fin 3) E) =
      systemMatrix.map (algebraMap K E) * homogeneousOriginUnit := by
  ext i j
  have hp : QuarticOrthogonal.extendedOperator E 3 ≠ 0 := by
    rw [← scalarCoefficients_origin]
    exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr
      scalarCoefficients_leading_ne_zero
  have h := ThirdOrderAffine.homogeneous_jet_equation
    (QuarticOrthogonal.extendedOperator E) hp
    (QuarticOrthogonal.Solutions.originSolution j)
    (QuarticOrthogonal.Solutions.originSolution_equation j)
  change (QuarticSolutionField.ambientMatrix.col j i)′ =
    (systemMatrix.map (algebraMap K E) *ᵥ QuarticSolutionField.ambientMatrix.col j) i
  rw [QuarticOrthogonal.Solutions.ordinary_column_jet, systemMatrix_origin]
  exact congrFun h i

/-- Every actual companion derivative is embedded in the origin logarithm field. -/
def originCompanionJet (n : ℕ) : E :=
  QuarticJet.Frobenius.coefficient
    (CompanionJets.jet (Companions.ordinaryCompanion 4 1) n)

theorem originCompanionJet_derivative (n : ℕ) :
    (originCompanionJet n)′ = originCompanionJet (n+1) := by
  change QuarticJet.Frobenius.logDerivative
    (QuarticJet.Frobenius.coefficient
      (CompanionJets.jet (Companions.ordinaryCompanion 4 1) n)) = _
  rw [QuarticJet.Frobenius.logDerivative, FormalLog.derivative_coefficient]
  exact congrArg QuarticJet.Frobenius.coefficient
    (CompanionJets.laurentD_jet (Companions.ordinaryCompanion 4 1) n)

/-- The actual three-jet companion column, with no initial coefficient removed. -/
def originColumn : Matrix (Fin 3) (Fin 1) E := fun i _ => originCompanionJet i.val

theorem originColumn_jet (j : Fin 1) :
    (fun i => originColumn i j) = ThirdConcomitant.jet (originCompanionJet 0) := by
  funext i
  fin_cases i <;> simp [originColumn, ThirdConcomitant.jet, originCompanionJet_derivative]

theorem originCompanion_scalar_equation :
    ThirdConcomitant.equation (fun i => algebraMap K E (scalarCoefficients i))
      (originCompanionJet 0) = algebraMap K E (forcingPolynomial 1) := by
  have h := congrArg QuarticJet.Frobenius.coefficient
    (companion_scalar_equation 1 (by decide))
  have hc (a : K) : QuarticJet.Frobenius.coefficient (QuarticJet.inc a) =
      algebraMap K E a := rfl
  simp only [map_sum, map_mul, hc] at h
  change (∑ k : Fin 4, algebraMap K E (scalarCoefficients k) * originCompanionJet k.val) =
    algebraMap K E (forcingPolynomial 1) at h
  simpa [ThirdConcomitant.equation, originCompanionJet_derivative,
    Fin.sum_univ_four] using h

theorem originColumn_equation :
    (fun i j => (originColumn i j)′) =
      systemMatrix.map (algebraMap K E) * originColumn +
        forcingColumn.map (algebraMap K E) := by
  have hp : algebraMap K E (scalarCoefficients 3) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K E).injective).mpr scalarCoefficients_leading_ne_zero
  have h := ThirdOrderAffine.jet_equation
    (fun i => algebraMap K E (scalarCoefficients i)) hp
    (originCompanionJet 0) (algebraMap K E (forcingPolynomial 1))
    originCompanion_scalar_equation
  have hf (i : Fin 3) (j : Fin 1) :
      algebraMap K E (forcingColumn i j) =
        ThirdOrderAffine.forcing (fun k => algebraMap K E (scalarCoefficients k))
          (algebraMap K E (forcingPolynomial 1)) i := by
    fin_cases i <;> simp [forcingColumn, ThirdOrderAffine.forcing]
  ext i j
  change ((fun k => originColumn k j) i)′ =
    (systemMatrix.map (algebraMap K E) *ᵥ (fun k => originColumn k j)) i +
      algebraMap K E (forcingColumn i j)
  rw [originColumn_jet, systemMatrix, ThirdOrderAffine.system_map, hf]
  exact congrFun h i

/-- The full actual quartic system with the first companion adjoined. -/
def originUnit : (Matrix Index Index E)ˣ := affineUnit homogeneousOriginUnit originColumn

theorem origin_equation : derivative (originUnit : Matrix Index Index E) =
    augmentedMatrix.map (algebraMap K E) * originUnit :=
  affineUnit_equation systemMatrix forcingColumn homogeneousOriginUnit originColumn
    homogeneousOrigin_equation originColumn_equation

/-- The actual companion and every successive derivative already belong
to the generated differential solution ring. -/
theorem originCompanionJet_mem_solutionRing (n : ℕ) :
    originCompanionJet n ∈ solutionRing (K := K) originUnit := by
  induction n with
  | zero =>
    have h := coordinate_mem_solutionRing (K := K) originUnit
      (.inl (.inl (0 : Fin 3), .inr (0 : Fin 1)))
    change originCompanionJet (0 : Fin 3).val ∈ solutionRing (K := K) originUnit at h
    simpa using h
  | succ n ih =>
    rw [← originCompanionJet_derivative]
    exact derivative_mem_solutionRing augmentedMatrix originUnit origin_equation _ ih

/-- Its field is generated exactly by the homogeneous fundamental coordinates
and the three actual companion derivatives. -/
theorem origin_generated_field :
    IntermediateField.adjoin K (Set.range (coordinates originUnit)) =
      IntermediateField.adjoin K (Set.range (coordinates homogeneousOriginUnit)) ⊔
        IntermediateField.adjoin K
          (Set.range fun p : Fin 3 × Fin 1 => originCompanionJet p.1.val) :=
  affineUnit_generated_field homogeneousOriginUnit originColumn

end
end BinomialPowerSums.QuarticCompanionAffine
