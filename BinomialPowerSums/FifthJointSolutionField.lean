import BinomialPowerSums.LowerOriginFundamental
import BinomialPowerSums.FifthGaloisFixedField
import BinomialPowerSums.DifferentialMatrixBlocks
import BinomialPowerSums.DifferentialMatrixFieldActions
import BinomialPowerSums.DifferentialGaloisExtension

/-!
# The actual joint fifth and lower companion solution field

Adjoining the complete lower fundamental matrix to the actual fifth
solution field gives a generated fundamental field over the original
parameter field. Its constants remain complex, and every fifth-field
differential automorphism extends to this joint field.
-/

namespace BinomialPowerSums.FifthJointSolutionField

open RelativePeriodAlgebra FifthComplex DifferentialMatrix FifthSolutionRingComparison
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] logarithmAlgebra laurentLogarithmTower logarithmDifferentialAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.inclusionAlgebra
attribute [local instance] FifthSolutionField.baseInclusionTower FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionField.inclusionDifferentialAlgebra
attribute [local instance] FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
attribute [local instance] FifthSolutionField.constantInclusionTower FifthSolutionField.originFractionRing
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000
set_option maxHeartbeats 600000

local instance jointOriginLaurentDifferential : Differential L := ⟨CompanionJets.laurentD⟩
local instance jointOriginLogDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance jointOriginLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

abbrev F := FifthSolutionField.Extension

local instance jointOriginBaseSMul : SMul K E := logarithmAlgebra.toSMul
local instance jointOriginBaseModule : Module K E :=
  @Algebra.toModule K E _ _ logarithmAlgebra
local instance jointOriginFifthSMul : SMul F E := FifthSolutionField.inclusionAlgebra.toSMul
local instance jointOriginFifthModule : Module F E :=
  @Algebra.toModule F E _ _ FifthSolutionField.inclusionAlgebra

def lowerMatrix : Matrix LowerEulerSystems.Index LowerEulerSystems.Index F :=
  LowerEulerSystems.ordinaryRationalMatrix.map (algebraMap K F)

theorem lower_equation_over_fifth : derivative (LowerOriginFundamental.fundamental :
    Matrix LowerEulerSystems.Index LowerEulerSystems.Index E) =
      lowerMatrix.map (algebraMap F E)*LowerOriginFundamental.fundamental := by
  rw [LowerOriginFundamental.fundamental_equation]
  congr 1
  ext i j
  exact IsScalarTower.algebraMap_apply K F E _

/-- The actual compositum, in the common formal origin field. -/
def field : IntermediateField F E :=
  fundamentalField (K := F) LowerOriginFundamental.fundamental

abbrev Joint := field

@[instance_reducible] def baseAlgebra : Algebra K Joint :=
  IntermediateField.algebra' field

@[instance_reducible] def constantAlgebra : Algebra ℂ Joint :=
  ((algebraMap K Joint).comp (algebraMap ℂ K)).toAlgebra

attribute [local instance] baseAlgebra constantAlgebra

theorem baseTower : IsScalarTower K F Joint :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem constantTower : IsScalarTower ℂ K Joint :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem constantFifthTower : IsScalarTower ℂ F Joint :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem inclusionTower : IsScalarTower K Joint E :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem constantInclusionTower : IsScalarTower ℂ Joint E :=
  IsScalarTower.of_algebraMap_eq FifthSolutionField.complex_constant_tower

attribute [local instance] baseTower constantTower constantFifthTower inclusionTower
attribute [local instance] constantInclusionTower

@[instance_reducible] def differential : Differential Joint :=
  fundamentalDifferential lowerMatrix LowerOriginFundamental.fundamental lower_equation_over_fifth

attribute [local instance] differential

theorem fifthDifferentialAlgebra : DifferentialAlgebra F Joint :=
  fundamentalDifferential_algebra lowerMatrix LowerOriginFundamental.fundamental
    lower_equation_over_fifth

theorem inclusionDifferentialAlgebra : DifferentialAlgebra Joint E :=
  fundamentalDifferential_inclusion lowerMatrix LowerOriginFundamental.fundamental
    lower_equation_over_fifth

theorem baseDifferentialAlgebra : DifferentialAlgebra K Joint where
  deriv_algebraMap a := Subtype.ext (deriv_algebraMap a)

attribute [local instance] fifthDifferentialAlgebra inclusionDifferentialAlgebra baseDifferentialAlgebra

theorem constants (a : Joint) (ha : a′ = 0) : ∃ c : ℂ, a = algebraMap ℂ Joint c := by
  obtain ⟨c,hc⟩ := FormalLog.Constants.logarithm_constants (a : E)
    (congrArg (fun x : Joint => (x : E)) ha)
  exact ⟨c,Subtype.ext (hc.trans (FifthSolutionField.complex_constant_tower c))⟩

theorem constant_derivative (c : ℂ) : (algebraMap ℂ Joint c)′ = 0 := by
  change (algebraMap K Joint (algebraMap ℂ K c))′ = 0
  rw [deriv_algebraMap,FifthSolutionField.base_constant_derivative,map_zero]

/-- The restricted lower fundamental matrix in the actual joint field. -/
def lowerUnit : (Matrix LowerEulerSystems.Index LowerEulerSystems.Index Joint)ˣ :=
  fundamentalUnit (K := F) LowerOriginFundamental.fundamental

theorem lowerUnit_equation_over_fifth : derivative (lowerUnit :
    Matrix LowerEulerSystems.Index LowerEulerSystems.Index Joint) =
      lowerMatrix.map (algebraMap F Joint)*lowerUnit :=
  fundamentalUnit_equation lowerMatrix LowerOriginFundamental.fundamental lower_equation_over_fifth

theorem lowerUnit_equation : derivative (lowerUnit :
    Matrix LowerEulerSystems.Index LowerEulerSystems.Index Joint) =
      LowerEulerSystems.ordinaryRationalMatrix.map (algebraMap K Joint)*lowerUnit := by
  rw [lowerUnit_equation_over_fifth]
  congr 1
  ext i j
  exact (IsScalarTower.algebraMap_apply K F Joint _).symm

theorem lower_generates : fundamentalField (K := F) lowerUnit = ⊤ :=
  fundamentalUnit_generates LowerOriginFundamental.fundamental

theorem lower_fractionRing : IsFractionRing (solutionRing (K := F) lowerUnit) Joint :=
  fundamentalUnit_fractionRing LowerOriginFundamental.fundamental

theorem origin_generates : fundamentalField (K := K) originUnit = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective OriginRing x
  exact (fundamentalField (K := K) originUnit).div_mem
    (IntermediateField.algebra_adjoin_le_adjoin K _ a.property)
    (IntermediateField.algebra_adjoin_le_adjoin K _ b.property)

/-- A full joint fundamental matrix over the original parameter field. -/
def jointUnit : (Matrix (Fin 4 ⊕ LowerEulerSystems.Index)
    (Fin 4 ⊕ LowerEulerSystems.Index) Joint)ˣ :=
  blockUnit (mapUnit (algebraMap F Joint) originUnit) lowerUnit

def jointMatrix : Matrix (Fin 4 ⊕ LowerEulerSystems.Index)
    (Fin 4 ⊕ LowerEulerSystems.Index) K :=
  Matrix.fromBlocks FifthSolutionField.systemMatrix 0 0 LowerEulerSystems.ordinaryRationalMatrix

theorem jointUnit_equation : derivative (jointUnit : Matrix _ _ Joint) =
    jointMatrix.map (algebraMap K Joint)*jointUnit := by
  apply blockUnit_equation
  · rw [mapUnit_val,derivative_map (algebraMap F Joint)
      (fun a => deriv_algebraMap a),origin_equation]
    change (algebraMap F Joint).mapMatrix (_*_) = _
    rw [map_mul]
    congr 1
    ext i j
    exact (IsScalarTower.algebraMap_apply K F Joint _).symm
  · exact lowerUnit_equation

theorem joint_generates : fundamentalField (K := K) jointUnit = ⊤ :=
  block_generates_tower originUnit lowerUnit origin_generates lower_generates

theorem joint_fractionRing : IsFractionRing (solutionRing (K := K) jointUnit) Joint :=
  block_fractionRing_tower originUnit lowerUnit origin_generates lower_generates

/-- Every automorphism of the actual fifth field extends to the actual joint field. -/
theorem lift_fifth_automorphism (σ : FifthSolutionField.Automorphism) :
    ∃ τ : Joint ≃ₐ[K] Joint, (∀ x, τ x′ = (τ x)′) ∧
      ∀ a : F, τ (algebraMap F Joint a) = algebraMap F Joint (σ.val a) := by
  have := joint_fractionRing
  exact exists_differential_automorphism_extension constants constant_derivative
    jointMatrix jointUnit jointUnit_equation σ.val (fun a => (σ.property a).symm)

/-- The lower Picard--Vessiot factor inside the actual joint field. -/
def lowerField : IntermediateField K Joint := fundamentalField (K := K) lowerUnit

theorem lowerField_stable (τ : Joint ≃ₐ[K] Joint) (hτ : ∀ x, τ x′ = (τ x)′)
    (x : Joint) (hx : x ∈ lowerField) : τ x ∈ lowerField :=
  fundamentalField_automorphism_mem constants LowerEulerSystems.ordinaryRationalMatrix
    lowerUnit lowerUnit_equation τ hτ x hx

end
end BinomialPowerSums.FifthJointSolutionField
