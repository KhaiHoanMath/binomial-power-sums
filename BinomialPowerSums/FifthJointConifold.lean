import BinomialPowerSums.FifthJointSolutionField
import BinomialPowerSums.FifthConifoldEmbedding
import BinomialPowerSums.DifferentialFieldNormality

/-!
# Conifold transvections fixing the complete lower solution field

Compare the lower systems over the already identified fifth solution
field. This produces a pointed joint embedding into the conifold
ambient field. Every lower solution becomes an ordinary fundamental
solution times a constant matrix, so every conifold logarithm
translation fixes the whole lower factor. Normality transports that
translation back to an actual automorphism of the joint origin field.
-/

namespace BinomialPowerSums.FifthJointConifold

open RelativePeriodAlgebra FifthComplex DifferentialMatrix FifthLocal
open FifthConifoldTranslations
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra FifthSolutionField.constantAlgebra
attribute [local instance] FifthSolutionField.constantTower
attribute [local instance] FifthJointSolutionField.baseAlgebra FifthJointSolutionField.constantAlgebra
attribute [local instance] FifthJointSolutionField.baseTower FifthJointSolutionField.constantTower
attribute [local instance] FifthJointSolutionField.constantFifthTower FifthJointSolutionField.differential
attribute [local instance] FifthJointSolutionField.baseDifferentialAlgebra
attribute [local instance] FifthJointSolutionField.fifthDifferentialAlgebra
attribute [local instance] FifthJointSolutionField.lower_fractionRing
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
attribute [local instance] FifthConifoldEmbedding.pointAlgebra
attribute [local instance] FifthConifoldEmbedding.pointDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000
set_option maxHeartbeats 600000

abbrev F := FifthSolutionField.Extension
abbrev Joint := FifthJointSolutionField.Joint
abbrev T := ConifoldField.Field

local instance jointConifoldFieldDifferential : Differential T := ⟨ConifoldField.originalDerivative⟩
local instance jointConifoldFifthSMul : SMul F T := FifthConifoldEmbedding.pointAlgebra.toSMul
local instance jointConifoldBaseSMul : SMul K T := FifthConifoldComplex.complexAlgebra.toSMul
local instance jointConifoldFifthModule : Module F T :=
  @Algebra.toModule F T _ _ FifthConifoldEmbedding.pointAlgebra
local instance jointConifoldBaseModule : Module K T :=
  @Algebra.toModule K T _ _ FifthConifoldComplex.complexAlgebra
local instance jointConifoldFifthTower : IsScalarTower K F T := FifthConifoldEmbedding.pointTower
local instance jointConifoldConstantTower : IsScalarTower ℂ F T :=
  FifthConifoldEmbedding.pointConstantTower

theorem lower_conifold_equation_over_fifth : derivative (FifthConifoldEmbedding.lowerUnit :
    Matrix LowerEulerSystems.Index LowerEulerSystems.Index T) =
      FifthJointSolutionField.lowerMatrix.map (algebraMap F T)*FifthConifoldEmbedding.lowerUnit := by
  rw [FifthConifoldEmbedding.lowerUnit_equation]
  congr 1
  ext i j
  exact IsScalarTower.algebraMap_apply K F T _

/-- A pointed differential embedding of the actual joint field into the
conifold ambient field, extending the already chosen fifth comparison. -/
theorem exists_pointed_embedding :
    ∃ f : Joint →ₐ[F] T, ∀ x, f x′ = (f x)′ :=
  exists_solutionField_embedding FifthJointSolutionField.constants
    FifthJointSolutionField.constant_derivative FifthConifoldComplex.constants
    FifthConifoldComplex.constant_derivative FifthJointSolutionField.lowerMatrix
    FifthJointSolutionField.lowerUnit FifthConifoldEmbedding.lowerUnit
    FifthJointSolutionField.lowerUnit_equation_over_fifth lower_conifold_equation_over_fifth

def pointedEmbedding : Joint →ₐ[F] T := Classical.choose exists_pointed_embedding

theorem pointedEmbedding_differential (x : Joint) :
    pointedEmbedding x′ = (pointedEmbedding x)′ :=
  Classical.choose_spec exists_pointed_embedding x

def comparison : Joint →ₐ[K] T := pointedEmbedding.restrictScalars K

theorem comparison_differential (x : Joint) : comparison x′ = (comparison x)′ :=
  pointedEmbedding_differential x

theorem comparison_fifth (x : F) :
    comparison (algebraMap F Joint x) = FifthConifoldEmbedding.embedding x :=
  pointedEmbedding.commutes x

private theorem translation_horizontal (t : ℂ) (x : T) (hx : x′ = 0) :
    ambientTranslation t x = x := by
  obtain ⟨c,rfl⟩ := FifthConifoldComplex.constants x hx
  rw [IsScalarTower.algebraMap_apply ℂ K T]
  exact (ambientTranslation t).commutes _

/-- The pointed image of every lower coordinate is fixed by the full
conifold logarithm-translation family. -/
theorem comparison_lower_fixed (t : ℂ)
    (i : (LowerEulerSystems.Index × LowerEulerSystems.Index) ⊕
      (LowerEulerSystems.Index × LowerEulerSystems.Index)) :
    ambientTranslation t (comparison (coordinates FifthJointSolutionField.lowerUnit i)) =
      comparison (coordinates FifthJointSolutionField.lowerUnit i) := by
  let U := FifthConifoldEmbedding.lowerUnit
  let V := mapUnit comparison.toRingHom FifthJointSolutionField.lowerUnit
  let M := U⁻¹*V
  have hV : derivative (V : Matrix LowerEulerSystems.Index LowerEulerSystems.Index T) =
      LowerEulerSystems.ordinaryRationalMatrix.map (algebraMap K T)*V := by
    rw [mapUnit_val,derivative_map comparison.toRingHom
      (fun a => (comparison_differential a).symm),FifthJointSolutionField.lowerUnit_equation]
    change comparison.toRingHom.mapMatrix (_*_) = _
    rw [map_mul]
    congr 1
    ext a b
    exact comparison.commutes _
  have hM : derivative (M : Matrix LowerEulerSystems.Index LowerEulerSystems.Index T) = 0 :=
    transition_horizontal U V _ FifthConifoldEmbedding.lowerUnit_equation hV
  have hUM : V = U*M := by dsimp [M]; group
  have hUfix : mapUnit (ambientTranslation t).toRingHom U = U := by
    apply Units.ext
    ext a b
    exact FifthConifoldEmbedding.lowerUnit_translation t a b
  have hMfix : mapUnit (ambientTranslation t).toRingHom M = M := by
    apply Units.ext
    ext a b
    exact translation_horizontal t _ (congrFun (congrFun hM a) b)
  have hVfix : mapUnit (ambientTranslation t).toRingHom V = V := by
    rw [hUM]
    change Units.map (ambientTranslation t).toRingHom.mapMatrix.toMonoidHom (U*M) = U*M
    rw [map_mul]
    exact congrArg₂ (·*·) hUfix hMfix
  have h := congrArg (fun W => coordinates W i) hVfix
  simp only [V,coordinates_mapUnit] at h
  change ambientTranslation t (comparison (coordinates FifthJointSolutionField.lowerUnit i)) =
    comparison (coordinates FifthJointSolutionField.lowerUnit i) at h
  exact h

/-- Every actual conifold flow lifts to the joint field while fixing
the complete lower solution field pointwise. -/
theorem conifold_lift (t : ℂ) :
    ∃ τ : Joint ≃ₐ[K] Joint, (∀ x, τ x′ = (τ x)′) ∧
      (∀ a : F, τ (algebraMap F Joint a) =
        algebraMap F Joint ((conifoldTranslation t).val a)) ∧
      ∀ x ∈ FifthJointSolutionField.lowerField, τ x = x := by
  let g : Joint →ₐ[K] T := (ambientTranslation t).toAlgHom.comp comparison
  have hg (a : Joint) : g a′ = (g a)′ := by
    change ambientTranslation t (comparison a′) = (ambientTranslation t (comparison a))′
    rw [comparison_differential,ambientTranslation_differential]
  obtain ⟨τ,hτ,hcomp⟩ := exists_automorphism_of_differential_embeddings
    FifthConifoldComplex.constants FifthJointSolutionField.jointMatrix
    FifthJointSolutionField.jointUnit FifthJointSolutionField.jointUnit_equation
    FifthJointSolutionField.joint_generates comparison g comparison_differential hg
  refine ⟨τ,hτ,?_,?_⟩
  · intro a
    apply comparison.injective
    change comparison (τ (algebraMap F Joint a)) =
      comparison (algebraMap F Joint ((conifoldTranslation t).val a))
    rw [hcomp,comparison_fifth]
    change ambientTranslation t (comparison (algebraMap F Joint a)) = _
    rw [comparison_fifth,FifthConifoldEmbedding.embedding_translation]
  · intro x hx
    have hc (i : (LowerEulerSystems.Index × LowerEulerSystems.Index) ⊕
        (LowerEulerSystems.Index × LowerEulerSystems.Index)) :
        τ (coordinates FifthJointSolutionField.lowerUnit i) =
          coordinates FifthJointSolutionField.lowerUnit i := by
      apply comparison.injective
      change comparison (τ (coordinates FifthJointSolutionField.lowerUnit i)) =
        comparison (coordinates FifthJointSolutionField.lowerUnit i)
      rw [hcomp]
      exact comparison_lower_fixed t i
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hc i
    | algebraMap a => exact τ.commutes a
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | mul x y _ _ hx hy => rw [map_mul,hx,hy]
    | inv x _ hx => rw [map_inv₀,hx]

end
end BinomialPowerSums.FifthJointConifold
