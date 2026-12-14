import BinomialPowerSums.QuarticFifthJointComparison
import BinomialPowerSums.DifferentialFractionGeneration
import BinomialPowerSums.DifferentialGaloisExtension

/-!
# The actual joint field and extension of fifth-power automorphisms

The joint fundamental matrix generates a Picard–Vessiot fraction field
with exactly the complex constants. The standalone fifth-power field
embeds through its generated solution ring, so differential automorphism
extension applies to an actual inclusion.
-/

namespace BinomialPowerSums.QuarticFifthJoint.Origin

open RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] algebra constantAlgebra differential differentialAlgebra constantTower ringDifferential
attribute [local instance] DifferentialFraction.differential
set_option backward.isDefEq.respectTransparency false

abbrev Extension := FractionRing Ring

@[instance_reducible] def fractionRingAlgebra : Algebra Ring Extension := OreLocalization.instAlgebra
@[instance_reducible] def fractionBaseAlgebra : Algebra K Extension :=
  OreLocalization.instAlgebra (R₀ := K) (R := Ring)

attribute [local instance] fractionRingAlgebra fractionBaseAlgebra

theorem fractionRingTower :
    @IsScalarTower K Ring Extension (inferInstance : Algebra K Ring).toSMul
      fractionRingAlgebra.toSMul fractionBaseAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] fractionRingTower

theorem ringBaseDifferentialAlgebra : DifferentialAlgebra K Ring :=
  DifferentialMatrix.ringDifferentialAlgebra systemMatrix fundamentalUnit equation

attribute [local instance] ringBaseDifferentialAlgebra
attribute [local instance] DifferentialFraction.differentialAlgebra

theorem fractionBaseDifferentialAlgebra : DifferentialAlgebra K Extension where
  deriv_algebraMap a := by
    change (algebraMap Ring Extension (algebraMap K Ring a))′ =
      algebraMap Ring Extension (algebraMap K Ring a′)
    rw [DifferentialFraction.derivative_algebraMap,deriv_algebraMap]

attribute [local instance] fractionBaseDifferentialAlgebra

@[instance_reducible] def fractionConstantAlgebra : Algebra ℂ Extension :=
  ((algebraMap K Extension).comp (algebraMap ℂ K)).toAlgebra

attribute [local instance] fractionConstantAlgebra

theorem fractionConstantTower :
    @IsScalarTower ℂ K Extension (inferInstance : Algebra ℂ K).toSMul
      fractionBaseAlgebra.toSMul fractionConstantAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] fractionConstantTower

/-- Faithful realization of the joint fraction field in the original formal field. -/
def fractionEmbedding : Extension →ₐ[K] Ambient :=
  DifferentialFraction.embedding Ring.val Subtype.val_injective

theorem fractionEmbedding_differential (x : Extension) :
    fractionEmbedding x′ = (fractionEmbedding x)′ :=
  DifferentialFraction.embedding_differential Ring.val Subtype.val_injective (fun _ => rfl) x

theorem fraction_constants (x : Extension) (hx : x′ = 0) :
    ∃ c : ℂ, x = algebraMap ℂ Extension c := by
  have hd : (fractionEmbedding x)′ = 0 := by
    rw [← fractionEmbedding_differential,hx,map_zero]
  obtain ⟨c,hc⟩ := constants (fractionEmbedding x) hd
  refine ⟨c,fractionEmbedding.injective ?_⟩
  change fractionEmbedding x = fractionEmbedding (algebraMap ℂ Extension c)
  rw [IsScalarTower.algebraMap_apply ℂ K Extension,fractionEmbedding.commutes]
  exact hc.trans (IsScalarTower.algebraMap_apply ℂ K Ambient c)

theorem fraction_constant_derivative (c : ℂ) : (algebraMap ℂ Extension c)′ = 0 := by
  rw [IsScalarTower.algebraMap_apply ℂ K Extension,deriv_algebraMap,
    FifthSolutionField.base_constant_derivative,map_zero]

def fractionUnit : (Matrix Index Index Extension)ˣ :=
  mapUnit (algebraMap Ring Extension) (ringMatrix (K := K) fundamentalUnit)

local instance : DistribMulAction Ring Ring :=
  (Semiring.toModule : _root_.Module Ring Ring).toDistribMulAction

set_option synthInstance.maxHeartbeats 100000 in
theorem fractionUnit_equation : derivative fractionUnit.val =
    systemMatrix.map (algebraMap K Extension)*fractionUnit.val :=
  fraction_system_equation (K := K) (R := Ring) (F := Extension) (n := Index)
    systemMatrix (ringMatrix (K := K) fundamentalUnit)
    (ringMatrix_equation systemMatrix fundamentalUnit equation)

/-- The exact fraction-field hypothesis required by differential extension. -/
theorem fractionUnit_generates :
    IsFractionRing (solutionRing (K := K) fractionUnit) Extension :=
  isFractionRing_generated_system (ringMatrix (K := K) fundamentalUnit)
    (ringMatrix_generates fundamentalUnit)

attribute [local instance] fractionUnit_generates

attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionRingComparison.originDifferential

private abbrev FifthRing := FifthSolutionRingComparison.OriginRing

local instance : Algebra FifthRing (FractionRing FifthRing) := OreLocalization.instAlgebra
local instance : Algebra K (FractionRing FifthRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := FifthRing)

private theorem fifthRing_mem (a : FifthRing) : fifthInclusion a ∈ Ring := by
  have hm : fifthInclusion (a : FifthSolutionField.Extension) ∈
      FifthRing.map fifthInclusion := Subalgebra.mem_map.mpr ⟨a,a.property,rfl⟩
  rw [image_solutionRing] at hm
  exact solutionRing_directSum_right quarticUnit fifthUnit hm

def fifthRingMap : FifthRing →ₐ[K] Ring :=
  (fifthInclusion.comp FifthRing.val).codRestrict Ring fifthRing_mem

theorem fifthRingMap_injective : Function.Injective fifthRingMap := by
  intro a b h
  apply Subtype.ext
  apply fifthInclusion.injective
  exact congrArg (fun x : Ring => (x : Ambient)) h

theorem fifthRingMap_differential (a : FifthRing) :
    fifthRingMap a′ = (fifthRingMap a)′ := by
  apply Subtype.ext
  exact (fifthInclusion_differential (a : FifthSolutionField.Extension)).symm

private def fifthToFraction : FifthRing →ₐ[K] Extension :=
  (DifferentialFraction.inclusion (K := K) (R := Ring)).comp fifthRingMap

private theorem fifthToFraction_injective : Function.Injective fifthToFraction :=
  (IsFractionRing.injective Ring Extension).comp fifthRingMap_injective

private theorem fifthToFraction_differential (a : FifthRing) :
    fifthToFraction a′ = (fifthToFraction a)′ := by
  change algebraMap Ring Extension (fifthRingMap a′) =
    (algebraMap Ring Extension (fifthRingMap a))′
  rw [DifferentialFraction.derivative_algebraMap,fifthRingMap_differential]

def fifthFractionMap : FractionRing FifthRing →ₐ[K] Extension :=
  DifferentialFraction.embedding fifthToFraction fifthToFraction_injective

theorem fifthFractionMap_differential (x : FractionRing FifthRing) :
    fifthFractionMap x′ = (fifthFractionMap x)′ :=
  DifferentialFraction.embedding_differential fifthToFraction fifthToFraction_injective
    fifthToFraction_differential x

/-- The actual standalone fifth Picard–Vessiot field inside the joint field. -/
def fifthEmbedding : FifthSolutionField.Extension →ₐ[K] Extension :=
  fifthFractionMap.comp FifthSolutionRingComparison.originFractionEquiv.symm.toAlgHom

theorem fifthEmbedding_differential (x : FifthSolutionField.Extension) :
    fifthEmbedding x′ = (fifthEmbedding x)′ := by
  have hs : FifthSolutionRingComparison.originFractionEquiv.symm x′ =
      (FifthSolutionRingComparison.originFractionEquiv.symm x)′ := by
    apply FifthSolutionRingComparison.originFractionEquiv.injective
    simpa only [AlgEquiv.apply_symm_apply] using
      (FifthSolutionRingComparison.originFractionEquiv_differential
        (FifthSolutionRingComparison.originFractionEquiv.symm x)).symm
  change fifthFractionMap (FifthSolutionRingComparison.originFractionEquiv.symm x′) =
    (fifthFractionMap (FifthSolutionRingComparison.originFractionEquiv.symm x))′
  rw [hs,fifthFractionMap_differential]

@[instance_reducible] def fifthAlgebra : Algebra FifthSolutionField.Extension Extension :=
  fifthEmbedding.toRingHom.toAlgebra

attribute [local instance] fifthAlgebra

private theorem fifth_algebraMap (x : FifthSolutionField.Extension) :
    algebraMap FifthSolutionField.Extension Extension x = fifthEmbedding x := rfl

theorem fifthTower :
    @IsScalarTower K FifthSolutionField.Extension Extension
      FifthSolutionField.baseAlgebra.toSMul fifthAlgebra.toSMul fractionBaseAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun a => (fifthEmbedding.commutes a).symm

theorem fifthDifferentialAlgebra : DifferentialAlgebra FifthSolutionField.Extension Extension :=
  ⟨fun x => (fifthEmbedding_differential x).symm⟩

attribute [local instance] fifthTower fifthDifferentialAlgebra

/-- Every genuine fifth-power differential automorphism extends to the
actual joint field. This proves the required projection surjectivity. -/
theorem exists_fifth_automorphism_extension (σ : FifthSolutionField.Automorphism) :
    ∃ τ : Extension ≃ₐ[K] Extension, (∀ x, τ x′ = (τ x)′) ∧
      ∀ x : FifthSolutionField.Extension, τ (fifthEmbedding x) = fifthEmbedding (σ.val x) := by
  obtain ⟨τ,hτ,hσ⟩ := exists_differential_automorphism_extension
    (C := ℂ) (K := K) (E := FifthSolutionField.Extension) (S := Extension)
    fraction_constants fraction_constant_derivative systemMatrix fractionUnit
    fractionUnit_equation σ.val (fun x => (σ.property x).symm)
  refine ⟨τ,hτ,?_⟩
  intro x
  simpa only [fifth_algebraMap] using hσ x

end
end BinomialPowerSums.QuarticFifthJoint.Origin
