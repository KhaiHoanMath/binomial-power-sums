import BinomialPowerSums.FifthConifoldTranslations

/-!
# The conifold translation in the certified origin coordinates

The constant-coordinate equivalence between the complete conifold and
origin horizontal systems is constructed without a numerical connection
matrix. It identifies the actual conifold automorphism matrices with
`1 + t N`, where `N` is nonzero, has rank one, and satisfies `N² = 0`.
-/

namespace BinomialPowerSums.FifthConifoldCoordinates

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FifthComplex
open FifthLocal FifthConifoldTransport FifthConifoldTranslations
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra FifthSolutionField.constantAlgebra
attribute [local instance] FifthSolutionField.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 2000

local instance : _root_.Module K FifthSolutionField.Extension :=
  @Algebra.toModule K FifthSolutionField.Extension _ _ FifthSolutionField.baseAlgebra

local instance : _root_.Module ℂ FifthSolutionField.Extension :=
  @Algebra.toModule ℂ FifthSolutionField.Extension _ _ FifthSolutionField.constantAlgebra

local instance : SMulCommClass K FifthSolutionField.Extension FifthSolutionField.Extension where
  smul_comm a b x := by
    simp only [Algebra.smul_def]
    ring

local instance : _root_.Module FifthSolutionField.Extension
    (FifthComplex.Module →ₗ[K] FifthSolutionField.Extension) := LinearMap.module

local instance : _root_.Module ℂ (FifthComplex.Module → FifthSolutionField.Extension) :=
  Pi.Function.module FifthComplex.Module ℂ FifthSolutionField.Extension

abbrev Vector := Fin 4 → ℂ

/-- The actual origin horizontal system with its complex coefficient vector. -/
def originSystem : Vector →ₗ[ℂ] (FifthComplex.Module → FifthSolutionField.Extension) where
  toFun c v := ∑ i, algebraMap ℂ FifthSolutionField.Extension (c i) *
    FifthSolutionField.basisFunctional i v
  map_add' c d := by
    funext v
    simp only [Pi.add_apply,RingHom.map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c a := by
    funext v
    change (∑ i, algebraMap ℂ FifthSolutionField.Extension (c*a i) *
      FifthSolutionField.basisFunctional i v) =
        algebraMap ℂ FifthSolutionField.Extension c *
          ∑ i, algebraMap ℂ FifthSolutionField.Extension (a i) *
            FifthSolutionField.basisFunctional i v
    simp only [RingHom.map_mul,Finset.mul_sum,mul_assoc]

theorem originSystem_injective : Function.Injective originSystem := by
  intro a b he
  have hsum : Fintype.linearCombination FifthSolutionField.Extension
      FifthSolutionField.basisFunctional
        (fun i => algebraMap ℂ FifthSolutionField.Extension (a i)) =
      Fintype.linearCombination FifthSolutionField.Extension
        FifthSolutionField.basisFunctional
          (fun i => algebraMap ℂ FifthSolutionField.Extension (b i)) := by
    apply LinearMap.ext
    intro v
    simpa only [Fintype.linearCombination_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul] using
      (show (∑ i, algebraMap ℂ FifthSolutionField.Extension (a i) *
          FifthSolutionField.basisFunctional i v) =
        (∑ i, algebraMap ℂ FifthSolutionField.Extension (b i) *
          FifthSolutionField.basisFunctional i v) from congrFun he v)
  have hab := FifthSolutionField.basisFunctional_independent.fintypeLinearCombination_injective hsum
  funext i
  exact (algebraMap ℂ FifthSolutionField.Extension).injective (congrFun hab i)

private theorem exists_coordinates (p : ConifoldModule.Parameters) :
    ∃ c : Vector, originSystem c = transportedSystem p := by
  obtain ⟨c,hc⟩ := Connection.constant_coordinates connection
    FifthSolutionField.basisFunctional FifthSolutionField.basisFunctional_solution
    FifthSolutionField.basisFunctional_independent FifthSolutionField.basisFunctional_span
    (fun a ha => (FifthSolutionField.constants a).mp ha)
    (transportedFunctional p) (transportedFunctional_solution p)
  exact ⟨c,funext fun v => (hc v).symm⟩

private def coordinate (p : ConifoldModule.Parameters) : Vector :=
  Classical.choose (exists_coordinates p)

private theorem coordinate_formula (p : ConifoldModule.Parameters) :
    originSystem (coordinate p) = transportedSystem p :=
  Classical.choose_spec (exists_coordinates p)

def coordinateMap : ConifoldModule.Parameters →ₗ[ℂ] Vector where
  toFun := coordinate
  map_add' p q := by
    apply originSystem_injective
    rw [originSystem.map_add,coordinate_formula,coordinate_formula,coordinate_formula,
      transportedSystem.map_add]
  map_smul' c p := by
    apply originSystem_injective
    rw [originSystem.map_smul,coordinate_formula,coordinate_formula,transportedSystem.map_smul]
    rfl

theorem coordinateMap_injective : Function.Injective coordinateMap := by
  intro p q he
  apply transportedSystem_injective
  rw [← coordinate_formula,← coordinate_formula]
  exact congrArg originSystem he

theorem coordinateMap_bijective : Function.Bijective coordinateMap := by
  have hdim : _root_.Module.finrank ℂ ConifoldModule.Parameters =
      _root_.Module.finrank ℂ Vector := by
    rw [FifthLocal.solutionSpace_finrank]
    simp [Vector]
  let : FiniteDimensional ℂ ConifoldModule.Parameters :=
    FiniteDimensional.of_finrank_pos (by rw [FifthLocal.solutionSpace_finrank]; decide)
  exact ⟨coordinateMap_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp coordinateMap_injective⟩

/-- The actual constant change of fundamental horizontal coordinates. -/
def coordinateEquiv : ConifoldModule.Parameters ≃ₗ[ℂ] Vector :=
  LinearEquiv.ofBijective coordinateMap coordinateMap_bijective

theorem coordinateEquiv_formula (p : ConifoldModule.Parameters) :
    originSystem (coordinateEquiv p) = transportedSystem p := coordinate_formula p

theorem inverse_coordinate_formula (c : Vector) :
    transportedSystem (coordinateEquiv.symm c) = originSystem c := by
  rw [← coordinateEquiv_formula,coordinateEquiv.apply_symm_apply]

/-- The conifold logarithmic coefficient, expressed in the origin coordinates. -/
def logarithmicCoefficient : Vector →ₗ[ℂ] ℂ where
  toFun c := (coordinateEquiv.symm c).val.2 1
  map_add' c d := by rw [coordinateEquiv.symm.map_add]; rfl
  map_smul' c d := by rw [coordinateEquiv.symm.map_smul]; rfl

/-- The nonzero conifold vanishing direction in the origin horizontal basis. -/
def vanishingVector : Vector :=
  coordinateEquiv (ConifoldModule.parameterVariation ConifoldModule.logarithmicPoint)

/-- The nilpotent endomorphism underlying the actual conifold action. -/
def nilpotentMap : Vector →ₗ[ℂ] Vector :=
  coordinateEquiv.toLinearMap.comp
    (ConifoldModule.parameterVariation.comp coordinateEquiv.symm.toLinearMap)

private theorem parameterVariation_formula (p : ConifoldModule.Parameters) :
    ConifoldModule.parameterVariation p =
      p.val.2 1 • ConifoldModule.parameterVariation ConifoldModule.logarithmicPoint := by
  apply ConifoldModule.functionals_injective
  rw [← ConifoldModule.functionals_parameterVariation,ConifoldModule.functionals.map_smul,
    ← ConifoldModule.functionals_parameterVariation,ConifoldModule.moduleVariation_formula]

theorem nilpotentMap_formula (c : Vector) :
    nilpotentMap c = logarithmicCoefficient c • vanishingVector := by
  change coordinateEquiv (ConifoldModule.parameterVariation (coordinateEquiv.symm c)) = _
  rw [parameterVariation_formula,coordinateEquiv.map_smul]
  rfl

theorem vanishingVector_ne_zero : vanishingVector ≠ 0 := by
  intro hz
  have hp : ConifoldModule.parameterVariation ConifoldModule.logarithmicPoint = 0 :=
    coordinateEquiv.injective (hz.trans coordinateEquiv.map_zero.symm)
  apply ConifoldModule.moduleVariation_top_ne_zero
  rw [ConifoldModule.functionals_parameterVariation,hp,ConifoldModule.functionals.map_zero]

theorem logarithmicCoefficient_at_logarithmicPoint :
    logarithmicCoefficient (coordinateEquiv ConifoldModule.logarithmicPoint) = 1 := by
  change (coordinateEquiv.symm (coordinateEquiv ConifoldModule.logarithmicPoint)).val.2 1 = 1
  rw [coordinateEquiv.symm_apply_apply]
  simp [ConifoldModule.logarithmicPoint,FifthLocal.logarithmicSolution]

theorem nilpotentMap_at_logarithmicPoint :
    nilpotentMap (coordinateEquiv ConifoldModule.logarithmicPoint) = vanishingVector := by
  rw [nilpotentMap_formula,logarithmicCoefficient_at_logarithmicPoint,one_smul]

theorem nilpotentMap_ne_zero : nilpotentMap ≠ 0 := by
  intro hz
  exact vanishingVector_ne_zero
    (nilpotentMap_at_logarithmicPoint.symm.trans
      (LinearMap.congr_fun hz (coordinateEquiv ConifoldModule.logarithmicPoint)))

theorem nilpotentMap_range : LinearMap.range nilpotentMap =
    Submodule.span ℂ {vanishingVector} := by
  ext v
  constructor
  · rintro ⟨c,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨logarithmicCoefficient c,(nilpotentMap_formula c).symm⟩
  · intro hv
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨t • coordinateEquiv ConifoldModule.logarithmicPoint,
      by rw [nilpotentMap.map_smul,nilpotentMap_at_logarithmicPoint]⟩

theorem nilpotentMap_rank : _root_.Module.finrank ℂ (LinearMap.range nilpotentMap) = 1 := by
  rw [nilpotentMap_range]
  exact finrank_span_singleton vanishingVector_ne_zero

theorem nilpotentMap_square_zero (c : Vector) : nilpotentMap (nilpotentMap c) = 0 := by
  change coordinateEquiv (ConifoldModule.parameterVariation (coordinateEquiv.symm
    (coordinateEquiv (ConifoldModule.parameterVariation (coordinateEquiv.symm c))))) = 0
  rw [coordinateEquiv.symm_apply_apply]
  have hp : ConifoldModule.parameterVariation
      (ConifoldModule.parameterVariation (coordinateEquiv.symm c)) = 0 := by
    apply Subtype.ext
    exact FifthLocal.variation_square_zero _
  rw [hp,coordinateEquiv.map_zero]

theorem originSystem_action (σ : FifthSolutionField.Automorphism) (c : Vector)
    (v : FifthComplex.Module) :
    σ.val (originSystem c v) =
      originSystem ((FifthSolutionField.actionMatrix σ).mulVec c) v := by
  change σ.val (∑ i, algebraMap ℂ FifthSolutionField.Extension (c i) *
    FifthSolutionField.basisFunctional i v) =
    ∑ i, algebraMap ℂ FifthSolutionField.Extension
      ((FifthSolutionField.actionMatrix σ).mulVec c i) * FifthSolutionField.basisFunctional i v
  simp only [map_sum,map_mul,FifthSolutionField.automorphism_constant,
    FifthSolutionField.action_formula,Matrix.mulVec,dotProduct,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Every actual conifold matrix acts by `x ↦ x + t N x` in the fixed
published origin basis. No compatibility of basis choices is assumed. -/
theorem actionMatrix_mulVec (t : ℂ) (c : Vector) :
    (FifthSolutionField.actionMatrix (conifoldTranslation t)).mulVec c =
      c + t • nilpotentMap c := by
  apply originSystem_injective
  funext v
  rw [← originSystem_action,originSystem.map_add,originSystem.map_smul]
  have h := transported_system_translation t (coordinateEquiv.symm c) v
  rw [inverse_coordinate_formula] at h
  change (conifoldTranslation t).val (originSystem c v) =
    originSystem c v + algebraMap ℂ FifthSolutionField.Extension t * originSystem (nilpotentMap c) v
  rw [h]
  congr 2
  change transportedSystem (ConifoldModule.parameterVariation (coordinateEquiv.symm c)) v =
    originSystem (coordinateEquiv (ConifoldModule.parameterVariation (coordinateEquiv.symm c))) v
  rw [coordinateEquiv_formula]

/-- The origin-basis matrix of the conifold nilpotent. -/
def nilpotentMatrix : Matrix (Fin 4) (Fin 4) ℂ := nilpotentMap.toMatrix'

theorem nilpotentMatrix_mulVec (x : Vector) : nilpotentMatrix.mulVec x = nilpotentMap x :=
  LinearMap.toMatrix'_mulVec nilpotentMap x

theorem nilpotentMatrix_ne_zero : nilpotentMatrix ≠ 0 := by
  intro hz
  apply nilpotentMap_ne_zero
  apply LinearMap.ext
  intro x
  change nilpotentMap x = 0
  rw [← nilpotentMatrix_mulVec,hz,Matrix.zero_mulVec]

theorem nilpotentMatrix_square_zero : nilpotentMatrix * nilpotentMatrix = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,nilpotentMatrix_mulVec,nilpotentMatrix_mulVec,
    nilpotentMap_square_zero,Matrix.zero_mulVec]

/-- An equality of actual representation matrices, not just of local parameter operators. -/
theorem actionMatrix_eq (t : ℂ) :
    FifthSolutionField.actionMatrix (conifoldTranslation t) = 1 + t • nilpotentMatrix := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [actionMatrix_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    nilpotentMatrix_mulVec]

theorem conifoldTurn_matrix :
    FifthSolutionField.actionMatrix conifoldTurn - 1 = nilpotentMatrix := by
  rw [← conifoldTranslation_one,actionMatrix_eq,one_smul,add_sub_cancel_left]

theorem conifoldTurn_matrix_nonzero : FifthSolutionField.actionMatrix conifoldTurn - 1 ≠ 0 := by
  rw [conifoldTurn_matrix]
  exact nilpotentMatrix_ne_zero

theorem conifoldTurn_matrix_square_zero :
    (FifthSolutionField.actionMatrix conifoldTurn - 1)^2 = 0 := by
  rw [conifoldTurn_matrix,pow_two,nilpotentMatrix_square_zero]

theorem conifoldTurn_matrix_rank :
    _root_.Module.finrank ℂ
      (LinearMap.range (FifthSolutionField.actionMatrix conifoldTurn - 1).toLin') = 1 := by
  rw [conifoldTurn_matrix,nilpotentMatrix,Matrix.toLin'_toMatrix']
  exact nilpotentMap_rank

end
end BinomialPowerSums.FifthConifoldCoordinates
