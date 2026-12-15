import BinomialPowerSums.QuarticCompanionConifoldContinuation
import BinomialPowerSums.QuarticFifthJointComparison

/-!
# Comparing the actual augmented quartic and fifth systems simultaneously

The origin system includes the actual canonical quartic particular companion.
At the conifold we construct a normalized full basis of the same augmented
equation. The differential comparison uses their complete invertible
fundamental matrices, without assuming a comparison of individual columns.
-/

namespace BinomialPowerSums.QuarticCompanionFifthJoint

open RelativePeriodAlgebra FifthComplex DifferentialMatrix FifthLocal
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false

abbrev Index := QuarticCompanionAffine.Index ⊕ Fin 4

def systemMatrix : Matrix Index Index K :=
  Matrix.fromBlocks QuarticCompanionAffine.augmentedMatrix 0 0 FifthSolutionField.systemMatrix

namespace Origin

open QuarticFifthJoint.Origin
attribute [local instance] algebra constantAlgebra differential differentialAlgebra constantTower
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

def quarticUnit : (Matrix QuarticCompanionAffine.Index QuarticCompanionAffine.Index Ambient)ˣ :=
  mapUnit copy.toRingHom QuarticCompanionAffine.originUnit

theorem quartic_equation : derivative quarticUnit.val =
    QuarticCompanionAffine.augmentedMatrix.map (algebraMap K Ambient) * quarticUnit.val := by
  rw [quarticUnit, mapUnit_val, derivative_map copy.toRingHom copy_differential,
    QuarticCompanionAffine.origin_equation]
  change copy.toRingHom.mapMatrix (_ * _) = _
  rw [map_mul]
  congr 1

def fundamentalUnit : (Matrix Index Index Ambient)ˣ :=
  directSumUnit quarticUnit QuarticFifthJoint.Origin.fifthUnit

theorem equation : derivative fundamentalUnit.val =
    systemMatrix.map (algebraMap K Ambient) * fundamentalUnit.val :=
  directSumUnit_equation _ _ quarticUnit QuarticFifthJoint.Origin.fifthUnit
    quartic_equation QuarticFifthJoint.Origin.fifth_equation

abbrev Ring := solutionRing (K := K) fundamentalUnit

@[instance_reducible] def ringDifferential : Differential Ring :=
  DifferentialMatrix.ringDifferential systemMatrix fundamentalUnit equation

end Origin

namespace Conifold

attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩

def fundamentalUnit : (Matrix Index Index ConifoldField.Field)ˣ :=
  directSumUnit QuarticCompanionAffine.Conifold.fundamentalUnit FifthConifoldComplex.fundamentalUnit

theorem equation : derivative fundamentalUnit.val =
    systemMatrix.map (algebraMap K ConifoldField.Field) * fundamentalUnit.val :=
  directSumUnit_equation _ _ QuarticCompanionAffine.Conifold.fundamentalUnit
    FifthConifoldComplex.fundamentalUnit QuarticCompanionAffine.Conifold.equation
    FifthSolutionRingComparison.conifold_equation

abbrev Ring := solutionRing (K := K) fundamentalUnit

@[instance_reducible] def ringDifferential : Differential Ring :=
  DifferentialMatrix.ringDifferential systemMatrix fundamentalUnit equation

end Conifold

attribute [local instance] QuarticFifthJoint.Origin.algebra
attribute [local instance] QuarticFifthJoint.Origin.constantAlgebra QuarticFifthJoint.Origin.differential
attribute [local instance] QuarticFifthJoint.Origin.differentialAlgebra QuarticFifthJoint.Origin.constantTower
attribute [local instance] Origin.ringDifferential Conifold.ringDifferential
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩

theorem origin_conifold_differential_equivalence :
    ∃ e : Origin.Ring ≃ₐ[K] Conifold.Ring, ∀ x, e x′ = (e x)′ :=
  exists_solutionRing_equiv QuarticFifthJoint.Origin.constants
    QuarticFifthJoint.Origin.constant_derivative FifthConifoldComplex.constants
    FifthConifoldComplex.constant_derivative systemMatrix Origin.fundamentalUnit
    Conifold.fundamentalUnit Origin.equation Conifold.equation

attribute [local instance] DifferentialFraction.differential

theorem origin_conifold_fraction_equivalence :
    ∃ e : FractionRing Origin.Ring ≃ₐ[K] FractionRing Conifold.Ring,
      ∀ x, e x′ = (e x)′ := by
  obtain ⟨e,he⟩ := origin_conifold_differential_equivalence
  exact ⟨DifferentialFraction.equivalence e,
    DifferentialFraction.equivalence_differential e he⟩

end
end BinomialPowerSums.QuarticCompanionFifthJoint
