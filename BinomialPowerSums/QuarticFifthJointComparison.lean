import BinomialPowerSums.QuarticAtFifthConifoldModule
import BinomialPowerSums.DifferentialDirectSum
import BinomialPowerSums.FifthConifoldTransport

/-!
# Comparing the actual joint quartic–fifth solution rings

The direct sum of the two origin systems and the direct sum of their
systems at the fifth conifold define isomorphic differential solution
rings.  A type copy of the origin ambient field keeps the two distinct
parameter embeddings and derivations separate in this comparison.
-/

namespace BinomialPowerSums.QuarticFifthJoint

open PeriodSubquotient RelativePeriodAlgebra FifthComplex DifferentialMatrix FifthLocal
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false

abbrev Index := Fin 3 ⊕ Fin 4

def systemMatrix : Matrix Index Index K :=
  Matrix.fromBlocks QuarticSolutionField.systemMatrix 0 0 FifthSolutionField.systemMatrix

namespace Origin

attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] QuarticSolutionField.baseAlgebra QuarticSolutionField.differential
attribute [local instance] QuarticSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

abbrev Ambient := ULift E

@[instance_reducible] def algebra : Algebra K Ambient :=
  (ULift.ringEquiv.symm.toRingHom.comp (algebraMap K E)).toAlgebra

@[instance_reducible] def constantAlgebra : Algebra ℂ Ambient :=
  (ULift.ringEquiv.symm.toRingHom.comp (algebraMap ℂ E)).toAlgebra

attribute [local instance] algebra constantAlgebra

def copy : E →ₐ[K] Ambient :=
  { ULift.ringEquiv.symm.toRingHom with commutes' := fun _ => rfl }

@[instance_reducible] def differential : Differential Ambient where
  deriv :=
    { toFun := fun x => ULift.up (QuarticJet.Frobenius.logDerivative x.down)
      map_add' := fun x y => congrArg ULift.up (map_add QuarticJet.Frobenius.logDerivative x.down y.down)
      map_smul' := fun a x => congrArg ULift.up
        (Derivation.map_smul QuarticJet.Frobenius.logDerivative a x.down)
      map_one_eq_zero' := congrArg ULift.up
        (Derivation.map_one_eq_zero QuarticJet.Frobenius.logDerivative)
      leibniz' := fun x y => congrArg ULift.up
        (Derivation.leibniz QuarticJet.Frobenius.logDerivative x.down y.down) }

attribute [local instance] differential

theorem copy_differential (x : E) : (copy x)′ = copy x′ := rfl

theorem differentialAlgebra : DifferentialAlgebra K Ambient where
  deriv_algebraMap a := by
    change copy ((algebraMap K E a)′) = copy (algebraMap K E a′)
    rw [deriv_algebraMap]

attribute [local instance] differentialAlgebra

theorem constantTower : IsScalarTower ℂ K Ambient := by
  apply IsScalarTower.of_algebraMap_eq
  intro c
  exact congrArg ULift.up (FifthSolutionField.complex_constant_tower c)

attribute [local instance] constantTower

theorem constants (x : Ambient) (hx : x′ = 0) :
    ∃ c : ℂ, x = algebraMap ℂ Ambient c := by
  have hd : QuarticJet.Frobenius.logDerivative x.down = 0 := congrArg ULift.down hx
  obtain ⟨c,hc⟩ := FormalLog.Constants.logarithm_constants x.down hd
  exact ⟨c,ULift.down_injective hc⟩

theorem constant_derivative (c : ℂ) : (algebraMap ℂ Ambient c)′ = 0 := by
  rw [IsScalarTower.algebraMap_apply ℂ K Ambient,deriv_algebraMap,
    FifthSolutionField.base_constant_derivative,map_zero]

def quarticInclusion : QuarticSolutionField.Extension →ₐ[K] Ambient :=
  copy.comp QuarticSolutionField.field.val

def fifthInclusion : FifthSolutionField.Extension →ₐ[K] Ambient :=
  copy.comp FifthSolutionField.field.val

theorem quarticInclusion_differential (x : QuarticSolutionField.Extension) :
    (quarticInclusion x)′ = quarticInclusion x′ := rfl

theorem fifthInclusion_differential (x : FifthSolutionField.Extension) :
    (fifthInclusion x)′ = fifthInclusion x′ := rfl

def quarticUnit : (Matrix (Fin 3) (Fin 3) Ambient)ˣ :=
  mapUnit quarticInclusion.toRingHom QuarticSolutionField.originUnit

def fifthUnit : (Matrix (Fin 4) (Fin 4) Ambient)ˣ :=
  mapUnit fifthInclusion.toRingHom FifthSolutionRingComparison.originUnit

theorem quartic_equation : derivative (quarticUnit : Matrix (Fin 3) (Fin 3) Ambient) =
    QuarticSolutionField.systemMatrix.map (algebraMap K Ambient)*quarticUnit := by
  rw [quarticUnit,mapUnit_val,
    derivative_map quarticInclusion.toRingHom quarticInclusion_differential,
    QuarticSolutionField.origin_equation]
  change quarticInclusion.toRingHom.mapMatrix (_*_) = _
  rw [map_mul]
  congr 1
  ext i j
  exact quarticInclusion.commutes (QuarticSolutionField.systemMatrix i j)

theorem fifth_equation : derivative (fifthUnit : Matrix (Fin 4) (Fin 4) Ambient) =
    FifthSolutionField.systemMatrix.map (algebraMap K Ambient)*fifthUnit := by
  rw [fifthUnit,mapUnit_val,
    derivative_map fifthInclusion.toRingHom fifthInclusion_differential,
    FifthSolutionRingComparison.origin_equation]
  change fifthInclusion.toRingHom.mapMatrix (_*_) = _
  rw [map_mul]
  congr 1
  ext i j
  exact fifthInclusion.commutes (FifthSolutionField.systemMatrix i j)

def fundamentalUnit : (Matrix Index Index Ambient)ˣ := directSumUnit quarticUnit fifthUnit

theorem equation : derivative (fundamentalUnit : Matrix Index Index Ambient) =
    systemMatrix.map (algebraMap K Ambient)*fundamentalUnit :=
  directSumUnit_equation _ _ quarticUnit fifthUnit quartic_equation fifth_equation

abbrev Ring := solutionRing (K := K) fundamentalUnit

@[instance_reducible] def ringDifferential : Differential Ring :=
  DifferentialMatrix.ringDifferential systemMatrix fundamentalUnit equation

attribute [local instance] ringDifferential

private def copiedQuarticFunctional (j : Fin 3) : QuarticComplex.Module →ₗ[K] Ambient :=
  copy.toLinearMap.comp (QuarticSolutionField.functional j)

private theorem quarticUnit_entry (i j : Fin 3) :
    (quarticUnit : Matrix (Fin 3) (Fin 3) Ambient) i j =
      copiedQuarticFunctional j (Pi.single i 1) := rfl

private theorem quarticFunctional_mem (j : Fin 3) (v : QuarticComplex.Module) :
    copiedQuarticFunctional j v ∈ Ring := by
  rw [← (Pi.basisFun K (Fin 3)).sum_repr v,map_sum]
  apply Ring.sum_mem
  intro i _
  rw [(copiedQuarticFunctional j).map_smul]
  simp only [Pi.basisFun_repr,Pi.basisFun_apply,Algebra.smul_def,← quarticUnit_entry]
  apply Ring.mul_mem (Ring.algebraMap_mem _)
  exact solutionRing_directSum_left quarticUnit fifthUnit
    (coordinate_mem_solutionRing quarticUnit (.inl (i,j)))

/-- The actual origin quartic system, valued in the generated joint ring. -/
def quarticFunctional (j : Fin 3) : QuarticComplex.Module →ₗ[K] Ring :=
  (copiedQuarticFunctional j).codRestrict Ring.toSubmodule (quarticFunctional_mem j)

@[simp] theorem quarticFunctional_coe (j : Fin 3) (v : QuarticComplex.Module) :
    (quarticFunctional j v : Ambient) = copy (QuarticSolutionField.functional j v) := rfl

theorem quarticFunctional_solution (j : Fin 3) :
    QuarticComplex.connection.IsSolution (quarticFunctional j) := by
  intro v
  apply Subtype.ext
  change (copy (QuarticSolutionField.functional j v))′ =
    copy (QuarticSolutionField.functional j (QuarticComplex.connection.deriv v))
  rw [copy_differential,QuarticSolutionField.functional_solution j]

end Origin

namespace Conifold

attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower

local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩

def fundamentalUnit : (Matrix Index Index ConifoldField.Field)ˣ :=
  directSumUnit QuarticAtFifthConifold.fundamentalUnit FifthConifoldComplex.fundamentalUnit

theorem equation : derivative (fundamentalUnit : Matrix Index Index ConifoldField.Field) =
    systemMatrix.map (algebraMap K ConifoldField.Field)*fundamentalUnit := by
  apply directSumUnit_equation
  · rw [QuarticAtFifthConifold.fundamentalUnit_val]
    exact QuarticAtFifthConifold.fundamentalMatrix_equation
  · exact FifthSolutionRingComparison.conifold_equation

abbrev Ring := solutionRing (K := K) fundamentalUnit

@[instance_reducible] def ringDifferential : Differential Ring :=
  DifferentialMatrix.ringDifferential systemMatrix fundamentalUnit equation

end Conifold

attribute [local instance] Origin.algebra Origin.constantAlgebra Origin.differential Origin.differentialAlgebra
attribute [local instance] Origin.constantTower Origin.ringDifferential Conifold.ringDifferential
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower

local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩

/-- Both complete actual systems can be compared simultaneously over `ℂ(z)`. -/
theorem origin_conifold_differential_equivalence :
    ∃ e : Origin.Ring ≃ₐ[K] Conifold.Ring, ∀ x, e x′ = (e x)′ :=
  exists_solutionRing_equiv Origin.constants Origin.constant_derivative
    FifthConifoldComplex.constants FifthConifoldComplex.constant_derivative
    systemMatrix Origin.fundamentalUnit Conifold.fundamentalUnit Origin.equation Conifold.equation

attribute [local instance] DifferentialFraction.differential

/-- The generated joint Picard–Vessiot fraction fields are differentially isomorphic. -/
theorem origin_conifold_fraction_equivalence :
    ∃ e : FractionRing Origin.Ring ≃ₐ[K] FractionRing Conifold.Ring,
      ∀ x, e x′ = (e x)′ := by
  obtain ⟨e,he⟩ := origin_conifold_differential_equivalence
  exact ⟨DifferentialFraction.equivalence e,
    DifferentialFraction.equivalence_differential e he⟩

end
end BinomialPowerSums.QuarticFifthJoint
