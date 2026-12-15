import BinomialPowerSums.QuarticFifthJointComparison
import BinomialPowerSums.DifferentialFractionGeneration
import BinomialPowerSums.DifferentialGaloisExtension
import BinomialPowerSums.FifthConifoldTranslations

/-!
# The joint conifold field with its actual quartic and fifth factors

The two fundamental systems at the fifth conifold generate a differential
fraction field with complex constants.  The published fifth-power field
embeds through its proved conifold comparison.  Every fifth automorphism
extends to this actual joint field; no extension assumption is introduced.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

/-- Restriction to a solution ring retains the ambient derivative after
coercion. Stating this generically keeps large concrete matrix proofs
opaque when comparing differential structures. -/
theorem solutionRing_derivative_coe
    {K S n : Type*} [Field K] [Field S] [Algebra K S]
    [Differential K] [Differential S] [DifferentialAlgebra K S]
    [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K S)*Y.val) :
    letI := ringDifferential A Y hY
    ∀ x : solutionRing (K := K) Y, ((x′ : solutionRing (K := K) Y) : S) = (x : S)′ := by
  let := ringDifferential A Y hY
  intro x
  rfl

/-- Inclusions of two actual solution rings commute with their restricted
derivations, independently of the defining differential equations. -/
theorem solutionRing_inclusion_differential
    {K S n m : Type*} [Field K] [Field S] [Algebra K S]
    [Differential K] [Differential S] [DifferentialAlgebra K S]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (B : Matrix m m K) (Z : (Matrix m m S)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K S)*Y.val)
    (hZ : derivative Z.val = B.map (algebraMap K S)*Z.val)
    (h : solutionRing (K := K) Y ≤ solutionRing (K := K) Z) :
    letI := ringDifferential A Y hY
    letI := ringDifferential B Z hZ
    ∀ x : solutionRing (K := K) Y,
      Subalgebra.inclusion h x′ = (Subalgebra.inclusion h x)′ := by
  let := ringDifferential A Y hY
  let := ringDifferential B Z hZ
  intro x
  apply Subtype.ext
  exact (solutionRing_derivative_coe A Y hY x).trans
    (solutionRing_derivative_coe B Z hZ (Subalgebra.inclusion h x)).symm

end
end BinomialPowerSums.DifferentialMatrix

namespace BinomialPowerSums.QuarticFifthRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix FifthLocal
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
attribute [local instance] QuarticFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
set_option backward.isDefEq.respectTransparency false

local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩

abbrev Ring := QuarticFifthJoint.Conifold.Ring
abbrev Extension := FractionRing Ring

@[instance_reducible] def ringAlgebra : Algebra Ring Extension := OreLocalization.instAlgebra
@[instance_reducible] def baseAlgebra : Algebra K Extension :=
  OreLocalization.instAlgebra (R₀ := K) (R := Ring)

attribute [local instance] ringAlgebra baseAlgebra

theorem ringTower :
    @IsScalarTower K Ring Extension (inferInstance : Algebra K Ring).toSMul
      ringAlgebra.toSMul baseAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] ringTower

theorem ringDifferentialAlgebra : DifferentialAlgebra K Ring :=
  DifferentialMatrix.ringDifferentialAlgebra QuarticFifthJoint.systemMatrix
    QuarticFifthJoint.Conifold.fundamentalUnit QuarticFifthJoint.Conifold.equation

attribute [local instance] ringDifferentialAlgebra
attribute [local instance] DifferentialFraction.differentialAlgebra

theorem differentialAlgebra : DifferentialAlgebra K Extension where
  deriv_algebraMap a := by
    change (algebraMap Ring Extension (algebraMap K Ring a))′ =
      algebraMap Ring Extension (algebraMap K Ring a′)
    rw [DifferentialFraction.derivative_algebraMap,deriv_algebraMap]

attribute [local instance] differentialAlgebra

@[instance_reducible] def constantAlgebra : Algebra ℂ Extension :=
  ((algebraMap K Extension).comp (algebraMap ℂ K)).toAlgebra

attribute [local instance] constantAlgebra

theorem constantTower :
    @IsScalarTower ℂ K Extension (inferInstance : Algebra ℂ K).toSMul
      baseAlgebra.toSMul constantAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] constantTower

/-- Faithful realization in the actual conifold logarithm field. -/
def ambientEmbedding : Extension →ₐ[K] ConifoldField.Field :=
  DifferentialFraction.embedding Ring.val Subtype.val_injective

theorem ambientEmbedding_differential (x : Extension) :
    ambientEmbedding x′ = (ambientEmbedding x)′ :=
  DifferentialFraction.embedding_differential Ring.val Subtype.val_injective (fun _ => rfl) x

theorem constants (x : Extension) (hx : x′ = 0) :
    ∃ c : ℂ, x = algebraMap ℂ Extension c := by
  have hd : (ambientEmbedding x)′ = 0 := by
    rw [← ambientEmbedding_differential,hx,map_zero]
  obtain ⟨c,hc⟩ := FifthConifoldComplex.constants (ambientEmbedding x) hd
  refine ⟨c,ambientEmbedding.injective ?_⟩
  change ambientEmbedding x = ambientEmbedding (algebraMap ℂ Extension c)
  rw [IsScalarTower.algebraMap_apply ℂ K Extension,ambientEmbedding.commutes]
  exact hc.trans (IsScalarTower.algebraMap_apply ℂ K ConifoldField.Field c)

theorem constant_derivative (c : ℂ) : (algebraMap ℂ Extension c)′ = 0 := by
  rw [IsScalarTower.algebraMap_apply ℂ K Extension,deriv_algebraMap,
    FifthSolutionField.base_constant_derivative,map_zero]

def fundamentalUnit : (Matrix QuarticFifthJoint.Index QuarticFifthJoint.Index Extension)ˣ :=
  mapUnit (algebraMap Ring Extension)
    (ringMatrix (K := K) QuarticFifthJoint.Conifold.fundamentalUnit)

local instance : DistribMulAction Ring Ring :=
  (Semiring.toModule : _root_.Module Ring Ring).toDistribMulAction

set_option synthInstance.maxHeartbeats 100000 in
theorem fundamentalUnit_equation : derivative fundamentalUnit.val =
    QuarticFifthJoint.systemMatrix.map (algebraMap K Extension)*fundamentalUnit.val :=
  fraction_system_equation (K := K) (R := Ring) (F := Extension)
    (n := QuarticFifthJoint.Index) QuarticFifthJoint.systemMatrix
    (ringMatrix (K := K) QuarticFifthJoint.Conifold.fundamentalUnit)
    (ringMatrix_equation _ _ QuarticFifthJoint.Conifold.equation)

theorem fundamentalUnit_generates :
    IsFractionRing (solutionRing (K := K) fundamentalUnit) Extension :=
  isFractionRing_generated_system
    (ringMatrix (K := K) QuarticFifthJoint.Conifold.fundamentalUnit)
    (ringMatrix_generates QuarticFifthJoint.Conifold.fundamentalUnit)

attribute [local instance] fundamentalUnit_generates
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionRingComparison.conifoldDifferential

abbrev FifthRing := FifthSolutionRingComparison.ConifoldRing

local instance : Algebra FifthRing (FractionRing FifthRing) := OreLocalization.instAlgebra
local instance : Algebra K (FractionRing FifthRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := FifthRing)

def fifthRingMap : FifthRing →ₐ[K] Ring :=
  Subalgebra.inclusion (solutionRing_directSum_right
    QuarticAtFifthConifold.fundamentalUnit FifthConifoldComplex.fundamentalUnit)

theorem fifthRingMap_injective : Function.Injective fifthRingMap :=
  Subalgebra.inclusion_injective _

theorem fifthRingMap_differential (a : FifthRing) :
    fifthRingMap a′ = (fifthRingMap a)′ :=
  solutionRing_inclusion_differential
    FifthSolutionField.systemMatrix FifthConifoldComplex.fundamentalUnit
    QuarticFifthJoint.systemMatrix QuarticFifthJoint.Conifold.fundamentalUnit
    FifthSolutionRingComparison.conifold_equation QuarticFifthJoint.Conifold.equation
    (solutionRing_directSum_right QuarticAtFifthConifold.fundamentalUnit
      FifthConifoldComplex.fundamentalUnit) a

def fifthToFraction : FifthRing →ₐ[K] Extension :=
  (DifferentialFraction.inclusion (K := K) (R := Ring)).comp fifthRingMap

theorem fifthToFraction_injective : Function.Injective fifthToFraction :=
  (IsFractionRing.injective Ring Extension).comp fifthRingMap_injective

theorem fifthToFraction_differential (a : FifthRing) :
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

/-- The published fifth-power solution field in the joint conifold field. -/
def fifthEmbedding : FifthSolutionField.Extension →ₐ[K] Extension :=
  fifthFractionMap.comp FifthConifoldTransport.comparison.symm.toAlgHom

theorem fifthEmbedding_differential (x : FifthSolutionField.Extension) :
    fifthEmbedding x′ = (fifthEmbedding x)′ := by
  have hs : FifthConifoldTransport.comparison.symm x′ =
      (FifthConifoldTransport.comparison.symm x)′ := by
    apply FifthConifoldTransport.comparison.injective
    simpa only [AlgEquiv.apply_symm_apply] using
      (FifthConifoldTransport.comparison_differential
        (FifthConifoldTransport.comparison.symm x)).symm
  change fifthFractionMap (FifthConifoldTransport.comparison.symm x′) =
    (fifthFractionMap (FifthConifoldTransport.comparison.symm x))′
  rw [hs,fifthFractionMap_differential]

@[instance_reducible] def fifthAlgebra : Algebra FifthSolutionField.Extension Extension :=
  fifthEmbedding.toRingHom.toAlgebra

attribute [local instance] fifthAlgebra

theorem fifthTower :
    @IsScalarTower K FifthSolutionField.Extension Extension
      FifthSolutionField.baseAlgebra.toSMul fifthAlgebra.toSMul baseAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun a => (fifthEmbedding.commutes a).symm

theorem fifthDifferentialAlgebra : DifferentialAlgebra FifthSolutionField.Extension Extension :=
  ⟨fun x => (fifthEmbedding_differential x).symm⟩

attribute [local instance] fifthTower fifthDifferentialAlgebra

theorem exists_fifth_extension (σ : FifthSolutionField.Automorphism) :
    ∃ τ : Extension ≃ₐ[K] Extension, (∀ x, τ x′ = (τ x)′) ∧
      ∀ x, τ (fifthEmbedding x) = fifthEmbedding (σ.val x) := by
  obtain ⟨τ,hτ,hσ⟩ := exists_differential_automorphism_extension
    (C := ℂ) (K := K) (E := FifthSolutionField.Extension) (S := Extension)
    constants constant_derivative QuarticFifthJoint.systemMatrix fundamentalUnit
    fundamentalUnit_equation σ.val (fun x => (σ.property x).symm)
  exact ⟨τ,hτ,hσ⟩

end
end BinomialPowerSums.QuarticFifthRelative
