import BinomialPowerSums.QuarticFifthAugmentedJointContinuation
import BinomialPowerSums.QuarticFifthRelativeAffineCriterion

/-!
# Full fifth companion action over the complete quartic companion field

The actual rank-ten origin field contains the previous joint field and the
full augmented fifth field with compatible homogeneous inclusions. Extending
the proved homogeneous relative action to this larger field and applying
the affine criterion recovers all eight companion translation parameters.
-/

namespace BinomialPowerSums.QuarticFifthAugmentedRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix QuarticFifthAugmentedJoint
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] QuarticCompanionFifthRelative.ringAlgebra
attribute [local instance] QuarticCompanionFifthRelative.baseAlgebra
attribute [local instance] QuarticCompanionFifthRelative.ringTower
attribute [local instance] QuarticCompanionFifthRelative.ringDifferentialAlgebra
attribute [local instance] QuarticCompanionFifthRelative.differentialAlgebra
attribute [local instance] DifferentialFraction.differential
attribute [local instance] QuarticFifthAugmentedJoint.baseAlgebra
attribute [local instance] QuarticFifthAugmentedJoint.differential
attribute [local instance] QuarticFifthAugmentedJoint.differentialAlgebra
attribute [local instance] QuarticFifthAugmentedJoint.constantAlgebra
attribute [local instance] QuarticFifthAugmentedJoint.constantTower
attribute [local instance] QuarticFifthAugmentedJoint.fundamentalUnit_generates
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthCompanionField.baseAlgebra FifthCompanionField.differential
attribute [local instance] FifthCompanionField.differentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 30000

/-- The complete quartic companion system transported into the rank-ten field. -/
def quarticUnit : (Matrix QuarticCompanionAffine.Index QuarticCompanionAffine.Index Extension)ˣ :=
  mapUnit oldEmbedding.toRingHom QuarticCompanionFifthRelative.quarticUnit

theorem quarticUnit_equation : derivative quarticUnit.val =
    QuarticCompanionAffine.augmentedMatrix.map (algebraMap K Extension)*quarticUnit.val := by
  rw [quarticUnit,mapUnit_val,
    derivative_map oldEmbedding.toRingHom (fun x => (oldEmbedding_differential x).symm),
    QuarticCompanionFifthRelative.quarticUnit_equation]
  change oldEmbedding.toRingHom.mapMatrix (_*_) = _
  rw [map_mul]
  congr 1
  all_goals
    apply Matrix.ext
    intro i j
    exact oldEmbedding.commutes (QuarticCompanionAffine.augmentedMatrix i j)

/-- The full quartic companion solution field inside the actual common field. -/
def quarticField : IntermediateField K Extension :=
  IntermediateField.adjoin K (Set.range (coordinates quarticUnit))

theorem quarticField_eq_image : quarticField =
    QuarticCompanionFifthRelative.quarticField.map oldEmbedding := by
  have he : oldEmbedding '' Set.range (coordinates QuarticCompanionFifthRelative.quarticUnit) =
      Set.range (coordinates quarticUnit) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    exact (coordinates_mapUnit oldEmbedding.toRingHom
      QuarticCompanionFifthRelative.quarticUnit i).symm
  rw [QuarticCompanionFifthRelative.quarticField,IntermediateField.adjoin_map,he]
  rfl

/-- The relative base is exactly the image of the complete actual quartic
origin field under the compatible differential comparison. -/
theorem quarticField_eq_actual_origin : quarticField =
    (oldEmbedding.comp QuarticCompanionFifthTransport.factorFractionMap).fieldRange := by
  rw [quarticField_eq_image,← QuarticCompanionFifthTransport.factorFractionMap_fieldRange]
  apply IntermediateField.toSubalgebra_injective
  simp only [IntermediateField.toSubalgebra_map,AlgHom.fieldRange_toSubalgebra,
    AlgHom.range_comp]

theorem actual_quartic_factor_mem
    (a : QuarticCompanionFifthTransport.Origin.QuarticRing) :
    oldRingMap (QuarticCompanionFifthTransport.Origin.quarticInclusion a) ∈ quarticField := by
  rw [← oldEmbedding_factorMap,quarticField_eq_image]
  exact ⟨QuarticCompanionFifthTransport.factorMap a,
    QuarticCompanionFifthTransport.factorMap_mem_quarticField a,rfl⟩

/-- Every homogeneous fifth automorphism has a supported lift in the larger
actual origin field. The compatibility theorem identifies its fifth action. -/
theorem homogeneous_supported (σ : FifthSolutionField.Automorphism) :
    ∃ τ : Extension ≃ₐ[K] Extension, (∀ x, τ x′ = (τ x)′) ∧
      (∀ x ∈ solutionRing (K := K) quarticUnit, τ x = x) ∧
      ∀ x, τ (fifthEmbedding (FifthCompanionField.homogeneousEmbedding x)) =
        fifthEmbedding (FifthCompanionField.homogeneousEmbedding (σ.val x)) := by
  obtain ⟨υ,hυ,hqυ,heυ⟩ :=
    QuarticCompanionFifthRelative.exists_supported_extension_of_embedding
      QuarticCompanionFifthOriginBridge.actualFifthEmbedding
      QuarticCompanionFifthOriginBridge.actualFifthEmbedding_differential σ
  let : Algebra QuarticCompanionFifthRelative.Extension Extension :=
    oldEmbedding.toRingHom.toAlgebra
  let : IsScalarTower K QuarticCompanionFifthRelative.Extension Extension :=
    IsScalarTower.of_algebraMap_eq fun a => (oldEmbedding.commutes a).symm
  let : DifferentialAlgebra QuarticCompanionFifthRelative.Extension Extension :=
    ⟨fun x => (oldEmbedding_differential x).symm⟩
  obtain ⟨τ,hτ,heτ⟩ := exists_differential_automorphism_extension
    constants constant_derivative systemMatrix fundamentalUnit fundamentalUnit_equation υ hυ
  have hi (x : QuarticCompanionFifthRelative.Extension) :
      τ (oldEmbedding x) = oldEmbedding (υ x) := heτ x
  refine ⟨τ,hτ,?_,?_⟩
  · intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [quarticUnit,coordinates_mapUnit]
      change τ (oldEmbedding (coordinates QuarticCompanionFifthRelative.quarticUnit i)) =
        oldEmbedding (coordinates QuarticCompanionFifthRelative.quarticUnit i)
      rw [hi,hqυ _ (IntermediateField.subset_adjoin K _ ⟨i,rfl⟩)]
    | algebraMap a => exact τ.commutes a
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | mul x y _ _ hx hy => rw [map_mul,hx,hy]
  · intro x
    rw [← homogeneous_compatibility,hi,heυ,homogeneous_compatibility]

/-- Every actual augmented fifth differential automorphism extends while
fixing the complete quartic companion solution field pointwise. -/
theorem every_fifth_supported (σ : FifthCompanionGalois.Automorphism) :
    ∃ τ : Extension ≃ₐ[K] Extension, (∀ x, τ x′ = (τ x)′) ∧
      (∀ x ∈ quarticField, τ x = x) ∧
      ∀ x, τ (fifthEmbedding x) = fifthEmbedding (σ.val x) :=
  FifthAffineRelativeCriterion.full_relative_action constants constant_derivative
    systemMatrix fundamentalUnit fundamentalUnit_equation
    QuarticCompanionAffine.augmentedMatrix quarticUnit quarticUnit_equation
    fifthEmbedding fifthEmbedding_differential homogeneous_supported σ

end
end BinomialPowerSums.QuarticFifthAugmentedRelative
