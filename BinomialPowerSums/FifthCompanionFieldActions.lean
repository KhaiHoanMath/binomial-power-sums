import BinomialPowerSums.FifthCompanionField
import BinomialPowerSums.DifferentialGaloisExtension
import BinomialPowerSums.DifferentialGaloisFixedField
import BinomialPowerSums.FifthConifoldCoordinates

/-!
# Relative automorphisms of the actual fifth-power companion field

The homogeneous solution field embeds as an actual differential subfield.
Every differential automorphism of it extends to the augmented field, and
the fixed field of the relative differential automorphisms is exactly that
homogeneous field. All generation and constant-field hypotheses are proved
for the constructed fundamental matrix.
-/

namespace BinomialPowerSums.FifthCompanionField

open PeriodSubquotient RelativePeriodAlgebra FifthComplex FifthCompanionAffine DifferentialMatrix
open FifthConifoldCoordinates
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra FifthComplex.parameter
attribute [local instance] rationalDifferentialAlgebra logarithmAlgebra
attribute [local instance] rationalLogarithmTower laurentLogarithmTower logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.inclusionAlgebra
attribute [local instance] FifthSolutionField.baseInclusionTower FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionField.inclusionDifferentialAlgebra
attribute [local instance] FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
attribute [local instance] baseAlgebra inclusionAlgebra baseInclusionTower differential
attribute [local instance] differentialAlgebra inclusionDifferentialAlgebra
attribute [local instance] constantAlgebra constantTower constantInclusionTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 2000

local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : CharZero FifthSolutionField.Extension :=
  charZero_of_injective_algebraMap (algebraMap ℂ FifthSolutionField.Extension).injective

local instance : _root_.Module K FifthSolutionField.Extension :=
  @Algebra.toModule K FifthSolutionField.Extension _ _ FifthSolutionField.baseAlgebra
local instance : _root_.Module K Extension := @Algebra.toModule K Extension _ _ baseAlgebra
local instance : _root_.Module ℂ FifthSolutionField.Extension :=
  @Algebra.toModule ℂ FifthSolutionField.Extension _ _ FifthSolutionField.constantAlgebra
local instance : _root_.Module ℂ Extension := @Algebra.toModule ℂ Extension _ _ constantAlgebra

/-- The actual inclusion of the homogeneous solution field. -/
def homogeneousEmbedding : FifthSolutionField.Extension →ₐ[K] Extension :=
  IntermediateField.inclusion homogeneous_le

@[instance_reducible] def homogeneousAlgebra : Algebra FifthSolutionField.Extension Extension :=
  homogeneousEmbedding.toRingHom.toAlgebra

attribute [local instance] homogeneousAlgebra

theorem homogeneousTower :
    @IsScalarTower K FifthSolutionField.Extension Extension
      FifthSolutionField.baseAlgebra.toSMul homogeneousAlgebra.toSMul baseAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem homogeneousConstantTower :
    @IsScalarTower ℂ FifthSolutionField.Extension Extension
      FifthSolutionField.constantAlgebra.toSMul homogeneousAlgebra.toSMul constantAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem homogeneousInclusionTower :
    @IsScalarTower FifthSolutionField.Extension Extension E
      homogeneousAlgebra.toSMul inclusionAlgebra.toSMul FifthSolutionField.inclusionAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem homogeneousDifferentialAlgebra : DifferentialAlgebra FifthSolutionField.Extension Extension :=
  ⟨fun _ ↦ Subtype.ext rfl⟩

attribute [local instance] homogeneousTower homogeneousConstantTower
attribute [local instance] homogeneousInclusionTower homogeneousDifferentialAlgebra

local instance : _root_.Module FifthSolutionField.Extension Extension :=
  @Algebra.toModule FifthSolutionField.Extension Extension _ _ homogeneousAlgebra

theorem companion_functional_mem (j : Fin 2) (v : FifthComplex.Module) :
    functional (Companions.ordinaryCompanion 5 j.succ.val) v ∈ field := by
  rw [functional_basis_expansion]
  apply field.sum_mem
  intro i _
  exact field.mul_mem (field.algebraMap_mem _)
    (coordinate_mem (.inl (.inl i,.inr j)))

/-- The two actual companion functionals, now valued in their generated field. -/
def companionFunctional (j : Fin 2) : FifthComplex.Module →ₗ[K] Extension :=
  (functional (Companions.ordinaryCompanion 5 j.succ.val)).codRestrict
    field.toSubalgebra.toSubmodule (companion_functional_mem j)

@[simp] theorem companionFunctional_coe (j : Fin 2) (v : FifthComplex.Module) :
    (companionFunctional j v : E) = functional (Companions.ordinaryCompanion 5 j.succ.val) v := rfl

theorem companionFunctional_defect (j : Fin 2) (v : FifthComplex.Module) :
    ∃ b : K, (companionFunctional j v)′-companionFunctional j (connection.deriv v) =
      algebraMap K Extension b := by
  obtain ⟨b,hb⟩ := companion_log_defect_rational j.succ v
  exact ⟨b,Subtype.ext hb⟩

/-- Every automorphism difference is homogeneous inside the actual generated field. -/
theorem companion_difference_solution (j : Fin 2) (τ : Extension ≃ₐ[K] Extension)
    (hτ : ∀ x : Extension, (τ x)′ = τ x′) :
    connection.IsSolution (τ.toLinearMap.comp (companionFunctional j)-companionFunctional j) := by
  intro v
  change (τ (companionFunctional j v)-companionFunctional j v)′ = _
  rw [Derivation.map_sub (Differential.deriv : Derivation ℤ Extension Extension),hτ]
  obtain ⟨b,hb⟩ := companionFunctional_defect j v
  rw [sub_eq_iff_eq_add.mp hb,map_add,τ.commutes]
  change algebraMap K Extension b+τ (companionFunctional j (connection.deriv v))-
      (algebraMap K Extension b+companionFunctional j (connection.deriv v)) =
      τ (companionFunctional j (connection.deriv v))-companionFunctional j (connection.deriv v)
  ring

private theorem companion_difference_solution_ambient (j : Fin 2)
    (τ : Extension ≃ₐ[K] Extension) (hτ : ∀ x : Extension, (τ x)′ = τ x′) :
    connection.IsSolution (field.val.toLinearMap.comp
      (τ.toLinearMap.comp (companionFunctional j)-companionFunctional j)) := by
  intro v
  exact congrArg (fun x : Extension ↦ (x : E)) (companion_difference_solution j τ hτ v)

/-- Automorphism differences lie in the original homogeneous solution field. -/
theorem companion_difference_mem_homogeneous (j : Fin 2)
    (τ : Extension ≃ₐ[K] Extension) (hτ : ∀ x : Extension, (τ x)′ = τ x′)
    (v : FifthComplex.Module) :
    ((τ (companionFunctional j v)-companionFunctional j v : Extension) : E) ∈
      FifthSolutionField.field :=
  FifthSolutionField.every_solution_value _
    (companion_difference_solution_ambient j τ hτ) v

/-- The difference has constant coordinates in the certified homogeneous basis. -/
theorem companion_difference_coordinates (j : Fin 2)
    (τ : Extension ≃ₐ[K] Extension) (hτ : ∀ x : Extension, (τ x)′ = τ x′) :
    ∃ c : Fin 4 → ℂ, ∀ v : FifthComplex.Module,
      ((τ (companionFunctional j v)-companionFunctional j v : Extension) : E) =
        ∑ i, algebraMap ℂ E (c i)*FifthSolutionField.functional i v :=
  Connection.constant_coordinates connection FifthSolutionField.functional
    FifthSolutionField.functional_solution FifthSolutionField.functional_independent
    FifthSolutionField.functional_span
    (fun a ha ↦ FormalLog.Constants.logarithm_constants a ha) _
    (companion_difference_solution_ambient j τ hτ)

theorem originSystem_inclusion (c : Vector) (v : FifthComplex.Module) :
    ((algebraMap FifthSolutionField.Extension Extension (originSystem c v) : Extension) : E) =
      ∑ i, algebraMap ℂ E (c i)*FifthSolutionField.functional i v := by
  change FifthSolutionField.field.val (originSystem c v) = _
  simp only [originSystem,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show FifthSolutionField.field.val
      (algebraMap ℂ FifthSolutionField.Extension (c i)) = algebraMap ℂ E (c i) from
      (FifthSolutionField.complex_constant_tower (c i)).symm]
  rfl

/-- Simultaneous constant translation coordinates for the two actual
positive companions, with equality in the generated field itself. -/
theorem companion_translations (τ : Extension ≃ₐ[K] Extension)
    (hτ : ∀ x : Extension, (τ x)′ = τ x′) :
    ∃ d : Fin 2 → Vector, ∀ j v,
      τ (companionFunctional j v)-companionFunctional j v =
        algebraMap FifthSolutionField.Extension Extension (originSystem (d j) v) := by
  choose d hd using fun j ↦ companion_difference_coordinates j τ hτ
  refine ⟨d,fun j v ↦ Subtype.ext ?_⟩
  exact (hd j v).trans (originSystem_inclusion (d j) v).symm

/-- Every differential symmetry of the actual homogeneous solution field
extends to the actual field containing both positive companions. -/
theorem extends_homogeneous_automorphism
    (σ : FifthSolutionField.Extension ≃ₐ[K] FifthSolutionField.Extension)
    (hσ : ∀ x, σ x′ = (σ x)′) :
    ∃ τ : Extension ≃ₐ[K] Extension, (∀ x, τ x′ = (τ x)′) ∧
      ∀ x : FifthSolutionField.Extension,
        τ (algebraMap FifthSolutionField.Extension Extension x) =
          algebraMap FifthSolutionField.Extension Extension (σ x) := by
  let := fractionRing
  exact exists_differential_automorphism_extension (C := ℂ)
    (fun a ha ↦ (constants a).mp ha)
    (fun c ↦ (constants _).mpr ⟨c,rfl⟩)
    augmentedSystem fundamentalUnit fundamentalUnit_equation σ hσ

theorem relative_fundamentalUnit_equation :
    derivative (fundamentalUnit : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) Extension) =
      (augmentedSystem.map (algebraMap K FifthSolutionField.Extension)).map
        (algebraMap FifthSolutionField.Extension Extension)*fundamentalUnit := by
  rw [fundamentalUnit_equation]
  congr 1

theorem relative_fundamentalUnit_generates :
    IntermediateField.adjoin FifthSolutionField.Extension
      (Set.range (coordinates fundamentalUnit)) = ⊤ := by
  apply top_unique
  intro x hxTop
  clear hxTop
  have hx : x ∈ IntermediateField.adjoin K (Set.range (coordinates fundamentalUnit)) := by
    rw [fundamentalUnit_generates]
    trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact IntermediateField.subset_adjoin _ _ hx
  | algebraMap a =>
    exact IntermediateField.algebraMap_mem _ (algebraMap K FifthSolutionField.Extension a)
  | add x y _ _ hx hy => exact IntermediateField.add_mem _ hx hy
  | mul x y _ _ hx hy => exact IntermediateField.mul_mem _ hx hy
  | inv x _ hx => exact IntermediateField.inv_mem _ hx

theorem relative_fractionRing :
    IsFractionRing (solutionRing (K := FifthSolutionField.Extension) fundamentalUnit) Extension := by
  let : FaithfulSMul (solutionRing (K := FifthSolutionField.Extension) fundamentalUnit) Extension :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  apply IsFractionRing.of_field
  intro x
  have hx : x ∈ IntermediateField.adjoin FifthSolutionField.Extension
      (Set.range (coordinates fundamentalUnit)) := by
    rw [relative_fundamentalUnit_generates]
    trivial
  obtain ⟨a,ha,b,hb,he⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,he⟩

/-- The relative fixed-field theorem has no extra realization or generation
hypothesis: it concerns the two actual constructed fields. -/
theorem fixed_over_homogeneous (x : Extension)
    (hx : ∀ σ : Extension ≃ₐ[FifthSolutionField.Extension] Extension,
      (∀ a : Extension, (σ a)′ = σ a′) → σ x = x) :
    ∃ a : FifthSolutionField.Extension,
      algebraMap FifthSolutionField.Extension Extension a = x := by
  let := relative_fractionRing
  exact DifferentialMatrix.fixed_element_mem_base (C := ℂ)
    (fun a ha ↦ (constants a).mp ha)
    (fun c ↦ (constants _).mpr ⟨c,rfl⟩)
    (augmentedSystem.map (algebraMap K FifthSolutionField.Extension))
    fundamentalUnit relative_fundamentalUnit_equation x hx

end
end BinomialPowerSums.FifthCompanionField
