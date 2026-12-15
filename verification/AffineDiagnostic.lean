import BinomialPowerSums.QuarticCompanionFifthOriginBridgeContinuation
import BinomialPowerSums.FifthCompanionFieldActions
import BinomialPowerSums.QuarticFifthRelativeAffineCriterion
import BinomialPowerSums.FifthCompanionRelativeOrbit
import BinomialPowerSums.QuarticRepresentativeDerivativeFields
import BinomialPowerSums.FifthCompanionTranscendenceBasis
import BinomialPowerSums.FifthCompanionShiftedJets
import BinomialPowerSums.SeedLogQuarticBasis
import BinomialPowerSums.QuarticJetGeneration
import BinomialPowerSums.IndependentDerivativeBlocks

-- SOURCE: BinomialPowerSums/QuarticFifthAugmentedJointContinuation.lean

/-!
# One actual origin field for the augmented quartic and fifth systems

The rank-four augmented quartic system and rank-six augmented fifth
system have a direct-sum fundamental matrix in the same formal logarithm
field. Its generated field has exactly the complex constants and is the
fraction field of its complete fundamental solution ring. It contains
the actual fifth augmented field and the earlier quartic-augmented,
fifth-homogeneous joint field, compatibly with their common factors.
-/

namespace BinomialPowerSums.QuarticFifthAugmentedJoint

open PeriodSubquotient RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] QuarticFifthJoint.Origin.algebra
attribute [local instance] QuarticFifthJoint.Origin.constantAlgebra
attribute [local instance] QuarticFifthJoint.Origin.differential
attribute [local instance] QuarticFifthJoint.Origin.differentialAlgebra
attribute [local instance] QuarticFifthJoint.Origin.constantTower
attribute [local instance] FifthCompanionField.baseAlgebra FifthCompanionField.inclusionAlgebra
attribute [local instance] FifthCompanionField.baseInclusionTower FifthCompanionField.differential
attribute [local instance] FifthCompanionField.differentialAlgebra
attribute [local instance] FifthCompanionField.inclusionDifferentialAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionRingComparison.originDifferential
attribute [local instance] QuarticCompanionFifthJoint.Origin.ringDifferential
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] QuarticCompanionFifthRelative.ringAlgebra
attribute [local instance] QuarticCompanionFifthRelative.baseAlgebra
attribute [local instance] QuarticCompanionFifthRelative.ringTower
attribute [local instance] QuarticCompanionFifthRelative.ringDifferentialAlgebra
attribute [local instance] QuarticCompanionFifthRelative.differentialAlgebra
attribute [local instance] DifferentialFraction.differential
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 30000

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

abbrev Ambient := QuarticFifthJoint.Origin.Ambient
abbrev Index := QuarticCompanionAffine.Index ⊕ (Fin 4 ⊕ Fin 2)

def systemMatrix : Matrix Index Index K :=
  Matrix.fromBlocks QuarticCompanionAffine.augmentedMatrix 0 0
    FifthCompanionAffine.augmentedSystem

namespace Origin

abbrev quarticUnit := QuarticCompanionFifthJoint.Origin.quarticUnit

def fifthInclusion : FifthCompanionField.Extension →ₐ[K] Ambient :=
  QuarticFifthJoint.Origin.copy.comp FifthCompanionField.field.val

theorem fifthInclusion_differential (x : FifthCompanionField.Extension) :
    (fifthInclusion x)′ = fifthInclusion x′ := rfl

def fifthUnit : (Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) Ambient)ˣ :=
  mapUnit fifthInclusion.toRingHom FifthCompanionField.fundamentalUnit

theorem fifth_equation : derivative fifthUnit.val =
    FifthCompanionAffine.augmentedSystem.map (algebraMap K Ambient)*fifthUnit.val := by
  rw [fifthUnit,mapUnit_val,
    derivative_map fifthInclusion.toRingHom fifthInclusion_differential,
    FifthCompanionField.fundamentalUnit_equation]
  change fifthInclusion.toRingHom.mapMatrix (_*_) = _
  rw [map_mul]
  congr 1

def fundamentalUnit : (Matrix Index Index Ambient)ˣ :=
  directSumUnit quarticUnit fifthUnit

theorem equation : derivative fundamentalUnit.val =
    systemMatrix.map (algebraMap K Ambient)*fundamentalUnit.val :=
  directSumUnit_equation _ _ quarticUnit fifthUnit
    QuarticCompanionFifthJoint.Origin.quartic_equation fifth_equation

abbrev Ring := solutionRing (K := K) fundamentalUnit

@[instance_reducible] def ringDifferential : Differential Ring :=
  DifferentialMatrix.ringDifferential systemMatrix fundamentalUnit equation

theorem homogeneousRing_le :
    solutionRing (K := K) QuarticFifthJoint.Origin.fifthUnit ≤
      solutionRing (K := K) fifthUnit := by
  apply Algebra.adjoin_le_iff.mpr
  rintro _ ⟨p,rfl⟩
  rcases p with ⟨i,j⟩ | ⟨i,j⟩
  · exact coordinate_mem_solutionRing fifthUnit (.inl (.inl i,.inl j))
  · exact coordinate_mem_solutionRing fifthUnit (.inr (.inl i,.inl j))

/-- The earlier actual rank-eight origin ring is a differential
subalgebra of the complete rank-ten origin ring. -/
theorem oldRing_le : QuarticCompanionFifthJoint.Origin.Ring ≤ Ring := by
  change solutionRing (K := K)
      (directSumUnit quarticUnit QuarticFifthJoint.Origin.fifthUnit) ≤
    solutionRing (K := K) (directSumUnit quarticUnit fifthUnit)
  rw [solutionRing_directSum,solutionRing_directSum]
  exact sup_le_sup le_rfl homogeneousRing_le

end Origin

/-- The actual generated joint field, inside the common origin model. -/
def field : IntermediateField K Ambient :=
  IntermediateField.adjoin K (Set.range (coordinates Origin.fundamentalUnit))

abbrev Extension := field

@[instance_reducible] def baseAlgebra : Algebra K Extension := field.toSubalgebra.algebra
@[instance_reducible] def inclusionAlgebra : Algebra Extension Ambient := field.toAlgebra
attribute [local instance] baseAlgebra inclusionAlgebra

theorem baseInclusionTower :
    @IsScalarTower K Extension Ambient baseAlgebra.toSMul inclusionAlgebra.toSMul
      QuarticFifthJoint.Origin.algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] baseInclusionTower

theorem coordinate_mem (i : (Index × Index) ⊕ (Index × Index)) :
    coordinates Origin.fundamentalUnit i ∈ field :=
  IntermediateField.subset_adjoin K _ ⟨i,rfl⟩

theorem derivative_mem (x : Ambient) (hx : x ∈ field) : x′ ∈ field := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    exact IntermediateField.algebra_adjoin_le_adjoin K _
      (derivative_mem_solutionRing systemMatrix Origin.fundamentalUnit Origin.equation x
        (Algebra.subset_adjoin hx))
  | algebraMap a =>
    rw [deriv_algebraMap]
    exact field.algebraMap_mem _
  | add x y _ _ hx hy =>
    rw [Derivation.map_add (Differential.deriv : Derivation ℤ Ambient Ambient) x y]
    exact field.add_mem hx hy
  | mul x y hx hy hdx hdy =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact field.add_mem (field.mul_mem hx hdy) (field.mul_mem hy hdx)
  | inv x hx hdx =>
    rw [Derivation.leibniz_inv]
    simpa only [smul_eq_mul,zpow_ofNat] using
      field.mul_mem (field.neg_mem (field.pow_mem (field.inv_mem hx) 2)) hdx

@[instance_reducible] def differential : Differential Extension :=
  Connection.restrictedDifferential field derivative_mem

attribute [local instance] differential

theorem differentialAlgebra : DifferentialAlgebra K Extension :=
  Connection.restrictedDifferential_algebra field derivative_mem

theorem inclusionDifferentialAlgebra : DifferentialAlgebra Extension Ambient :=
  Connection.restrictedDifferential_inclusion field derivative_mem

attribute [local instance] differentialAlgebra inclusionDifferentialAlgebra

def fundamentalUnit : (Matrix Index Index Extension)ˣ where
  val := fun i j => ⟨Origin.fundamentalUnit.val i j,coordinate_mem (.inl (i,j))⟩
  inv := fun i j => ⟨(↑Origin.fundamentalUnit⁻¹ : Matrix Index Index Ambient) i j,
    coordinate_mem (.inr (i,j))⟩
  val_inv := by
    apply Matrix.map_injective (f := field.val) Subtype.val_injective
    change field.val.toRingHom.mapMatrix (_*_) = field.val.toRingHom.mapMatrix 1
    rw [map_mul,map_one]
    exact Origin.fundamentalUnit.mul_inv
  inv_val := by
    apply Matrix.map_injective (f := field.val) Subtype.val_injective
    change field.val.toRingHom.mapMatrix (_*_) = field.val.toRingHom.mapMatrix 1
    rw [map_mul,map_one]
    exact Origin.fundamentalUnit.inv_mul

theorem fundamentalUnit_coordinate (i : (Index × Index) ⊕ (Index × Index)) :
    ((coordinates fundamentalUnit i : Extension) : Ambient) =
      coordinates Origin.fundamentalUnit i := by
  rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;> rfl

theorem fundamentalUnit_equation : derivative fundamentalUnit.val =
    systemMatrix.map (algebraMap K Extension)*fundamentalUnit.val := by
  apply Matrix.map_injective (f := field.val) Subtype.val_injective
  change field.val.toRingHom.mapMatrix (derivative _) = field.val.toRingHom.mapMatrix (_*_)
  rw [map_mul]
  exact Origin.equation

theorem fundamentalUnit_generated_field :
    IntermediateField.adjoin K (Set.range (coordinates fundamentalUnit)) = ⊤ := by
  apply field.lift_injective
  rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← Set.range_comp]
  have he : Subtype.val ∘ coordinates fundamentalUnit = coordinates Origin.fundamentalUnit := by
    funext i
    exact fundamentalUnit_coordinate i
  rw [he]
  rfl

theorem fundamentalUnit_generates :
    IsFractionRing (solutionRing (K := K) fundamentalUnit) Extension := by
  let : FaithfulSMul (solutionRing (K := K) fundamentalUnit) Extension :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  apply IsFractionRing.of_field
  intro x
  have hx : x ∈ IntermediateField.adjoin K (Set.range (coordinates fundamentalUnit)) := by
    rw [fundamentalUnit_generated_field]
    trivial
  obtain ⟨a,ha,b,hb,he⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,he⟩

@[instance_reducible] def constantAlgebra : Algebra ℂ Extension :=
  ((algebraMap K Extension).comp (algebraMap ℂ K)).toAlgebra

attribute [local instance] constantAlgebra

theorem constantTower : IsScalarTower ℂ K Extension :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] constantTower

theorem constants (x : Extension) (hx : x′ = 0) :
    ∃ c : ℂ, x = algebraMap ℂ Extension c := by
  have hd : (x : Ambient)′ = 0 := congrArg (fun a : Extension => (a : Ambient)) hx
  obtain ⟨c,hc⟩ := QuarticFifthJoint.Origin.constants (x : Ambient) hd
  refine ⟨c,Subtype.ext ?_⟩
  exact hc.trans (IsScalarTower.algebraMap_apply ℂ K Ambient c)

theorem constant_derivative (c : ℂ) : (algebraMap ℂ Extension c)′ = 0 := by
  rw [IsScalarTower.algebraMap_apply ℂ K Extension,deriv_algebraMap,
    FifthSolutionField.base_constant_derivative,map_zero]

theorem copiedFifth_mem (x : E) (hx : x ∈ FifthCompanionField.field) :
    QuarticFifthJoint.Origin.copy x ∈ field := by
  change x ∈ IntermediateField.adjoin K
    (Set.range (coordinates FifthCompanionAffine.augmentedUnit)) at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    have he : QuarticFifthJoint.Origin.copy
        (coordinates FifthCompanionAffine.augmentedUnit i) = coordinates Origin.fifthUnit i := by
      rcases i with ⟨i,j⟩ | ⟨i,j⟩ <;> rfl
    rw [he]
    exact IntermediateField.algebra_adjoin_le_adjoin K _
      (solutionRing_directSum_right Origin.quarticUnit Origin.fifthUnit
        (coordinate_mem_solutionRing Origin.fifthUnit i))
  | algebraMap a =>
    rw [QuarticFifthJoint.Origin.copy.commutes]
    exact field.algebraMap_mem a
  | add x y _ _ hx hy =>
    rw [map_add QuarticFifthJoint.Origin.copy x y]
    exact field.add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul QuarticFifthJoint.Origin.copy x y]
    exact field.mul_mem hx hy
  | inv x _ hx =>
    rw [map_inv₀ QuarticFifthJoint.Origin.copy x]
    exact field.inv_mem hx

/-- The literal actual fifth augmented field inside the joint origin field. -/
def fifthEmbedding : FifthCompanionField.Extension →ₐ[K] Extension :=
  Origin.fifthInclusion.codRestrict field.toSubalgebra (fun x => copiedFifth_mem x x.property)

theorem fifthEmbedding_value (x : FifthCompanionField.Extension) :
    (fifthEmbedding x : Ambient) = QuarticFifthJoint.Origin.copy (x : E) := rfl

theorem fifthEmbedding_injective : Function.Injective fifthEmbedding :=
  fifthEmbedding.injective

theorem fifthEmbedding_differential (x : FifthCompanionField.Extension) :
    fifthEmbedding x′ = (fifthEmbedding x)′ := by
  apply Subtype.ext
  rfl

abbrev OldRing := QuarticCompanionFifthJoint.Origin.Ring

def oldRingMap : OldRing →ₐ[K] Extension :=
  OldRing.val.codRestrict field.toSubalgebra fun x =>
    IntermediateField.algebra_adjoin_le_adjoin K _ (Origin.oldRing_le x.property)

theorem oldRingMap_value (a : OldRing) : (oldRingMap a : Ambient) = (a : Ambient) := rfl

theorem oldRingMap_injective : Function.Injective oldRingMap := by
  intro a b h
  apply Subtype.ext
  exact congrArg (fun x : Extension => (x : Ambient)) h

theorem oldRingMap_differential (x : OldRing) : oldRingMap x′ = (oldRingMap x)′ := by
  apply Subtype.ext
  exact solutionRing_derivative_coe QuarticCompanionFifthJoint.systemMatrix
    QuarticCompanionFifthJoint.Origin.fundamentalUnit QuarticCompanionFifthJoint.Origin.equation x

local instance : Algebra OldRing (FractionRing OldRing) := OreLocalization.instAlgebra
local instance : Algebra K (FractionRing OldRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := OldRing)

def oldFractionMap : FractionRing OldRing →ₐ[K] Extension :=
  DifferentialFraction.embedding oldRingMap oldRingMap_injective

theorem oldFractionMap_differential (x : FractionRing OldRing) :
    oldFractionMap x′ = (oldFractionMap x)′ :=
  DifferentialFraction.embedding_differential oldRingMap oldRingMap_injective
    oldRingMap_differential x

/-- The former conifold joint field, transported through its actual
origin comparison into the larger actual origin field. -/
def oldEmbedding : QuarticCompanionFifthRelative.Extension →ₐ[K] Extension :=
  oldFractionMap.comp
    (DifferentialFraction.equivalence QuarticCompanionFifthTransport.jointComparison.symm).toAlgHom

theorem oldEmbedding_injective : Function.Injective oldEmbedding :=
  oldEmbedding.injective

theorem oldEmbedding_differential (x : QuarticCompanionFifthRelative.Extension) :
    oldEmbedding x′ = (oldEmbedding x)′ := by
  have hs : ∀ a : QuarticCompanionFifthJoint.Conifold.Ring,
      QuarticCompanionFifthTransport.jointComparison.symm a′ =
        (QuarticCompanionFifthTransport.jointComparison.symm a)′ := by
    intro a
    apply QuarticCompanionFifthTransport.jointComparison.injective
    rw [AlgEquiv.apply_symm_apply,
      QuarticCompanionFifthTransport.jointComparison_differential,
      AlgEquiv.apply_symm_apply]
  change oldFractionMap ((DifferentialFraction.equivalence
      QuarticCompanionFifthTransport.jointComparison.symm) x′) = _
  rw [DifferentialFraction.equivalence_differential _ hs,oldFractionMap_differential]
  rfl

theorem oldEmbedding_jointMap (a : OldRing) :
    oldEmbedding (QuarticCompanionFifthTransport.jointMap a) = oldRingMap a := by
  change oldFractionMap ((DifferentialFraction.equivalence
      QuarticCompanionFifthTransport.jointComparison.symm)
      (algebraMap QuarticCompanionFifthJoint.Conifold.Ring
        QuarticCompanionFifthRelative.Extension (QuarticCompanionFifthTransport.jointComparison a))) = _
  rw [DifferentialFraction.equivalence_algebraMap,AlgEquiv.symm_apply_apply]
  exact DifferentialFraction.embedding_algebraMap oldRingMap oldRingMap_injective a

/-- Compatibility on the complete actual quartic source factor. -/
theorem oldEmbedding_factorMap (a : QuarticCompanionFifthTransport.Origin.QuarticRing) :
    oldEmbedding (QuarticCompanionFifthTransport.factorMap a) =
      oldRingMap (QuarticCompanionFifthTransport.Origin.quarticInclusion a) :=
  oldEmbedding_jointMap _

private theorem agree_of_fraction_generators
    {K R F S : Type*} [CommRing K] [CommRing R] [IsDomain R]
    [Field F] [Field S] [Algebra K R] [Algebra K F] [Algebra K S]
    (e : FractionRing R ≃ₐ[K] F) (i : R →ₐ[K] F)
    (he : ∀ a : R, e (algebraMap R (FractionRing R) a) = i a)
    (f g : F →ₐ[K] S) (h : ∀ a : R, f (i a) = g (i a))
    (x : F) : f x = g x := by
  obtain ⟨y,rfl⟩ := e.surjective x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R y
  simp only [map_div₀,he,h]

local instance : Algebra FifthSolutionRingComparison.OriginRing
    (FractionRing FifthSolutionRingComparison.OriginRing) := OreLocalization.instAlgebra
local instance : Algebra K (FractionRing FifthSolutionRingComparison.OriginRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := FifthSolutionRingComparison.OriginRing)

private theorem fifthRingMap_value (a : FifthSolutionRingComparison.OriginRing) :
    (QuarticCompanionFifthOriginBridge.Origin.fifthRingMap a : Ambient) =
      QuarticFifthJoint.Origin.fifthInclusion (a : FifthSolutionField.Extension) := rfl

private theorem copied_homogeneousEmbedding (x : FifthSolutionField.Extension) :
    QuarticFifthJoint.Origin.copy
      (FifthCompanionField.homogeneousEmbedding x : E) =
      QuarticFifthJoint.Origin.fifthInclusion x := rfl

private theorem oldRingMap_fifth (a : FifthSolutionRingComparison.OriginRing) :
    oldRingMap (QuarticCompanionFifthOriginBridge.Origin.fifthRingMap a) =
      fifthEmbedding (FifthCompanionField.homogeneousEmbedding a) := by
  apply Subtype.ext
  rw [oldRingMap_value,fifthRingMap_value,fifthEmbedding_value,copied_homogeneousEmbedding]

theorem homogeneous_compatibility_ring (a : FifthSolutionRingComparison.OriginRing) :
    oldEmbedding (QuarticCompanionFifthOriginBridge.actualFifthEmbedding
      (a : FifthSolutionField.Extension)) =
    fifthEmbedding (FifthCompanionField.homogeneousEmbedding a) :=
  (congrArg oldEmbedding (QuarticCompanionFifthOriginBridge.actualFifthEmbedding_ring a)).trans
    ((oldEmbedding_jointMap _).trans (oldRingMap_fifth a))

/-- The common homogeneous fifth field has the same image through
the old joint comparison and the literal fifth augmented embedding. -/
theorem homogeneous_compatibility (x : FifthSolutionField.Extension) :
    oldEmbedding (QuarticCompanionFifthOriginBridge.actualFifthEmbedding x) =
      fifthEmbedding (FifthCompanionField.homogeneousEmbedding x) :=
  agree_of_fraction_generators FifthSolutionRingComparison.originFractionEquiv
    FifthSolutionRingComparison.OriginRing.val
    FifthSolutionRingComparison.originFractionMap_algebraMap
    (oldEmbedding.comp QuarticCompanionFifthOriginBridge.actualFifthEmbedding)
    (fifthEmbedding.comp FifthCompanionField.homogeneousEmbedding)
    homogeneous_compatibility_ring x

end
end BinomialPowerSums.QuarticFifthAugmentedJoint


-- SOURCE: BinomialPowerSums/QuarticFifthRelativeAugmentedAction.lean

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


-- SOURCE: BinomialPowerSums/QuarticFifthRelativeAugmentedJets.lean

/-!
# Twelve fifth-power jets over the complete quartic companion field

The common actual origin field supports every augmented fifth symmetry
while fixing the complete quartic companion field. Its three canonical
four-jet blocks are consequently jointly algebraically independent over
that field and give twelve rational relative coordinates.
-/

namespace BinomialPowerSums.QuarticFifthAugmentedRelative

open RelativePeriodAlgebra FifthComplex QuarticFifthAugmentedJoint
open scoped RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] QuarticFifthAugmentedJoint.baseAlgebra
attribute [local instance] QuarticFifthAugmentedJoint.constantAlgebra
attribute [local instance] QuarticFifthAugmentedJoint.constantTower
attribute [local instance] FifthCompanionField.baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000

local instance : Field Extension := inferInstance
local instance : Field quarticField := inferInstance
local instance : Algebra quarticField Extension := quarticField.toAlgebra

/-- The actual canonical fifth-power derivatives inside the common field. -/
def fifthJetTuple (p : Fin 3 × Fin 4) : Extension :=
  fifthEmbedding (FifthCompanionJets.allTuple p)

/-- All three canonical four-jet blocks stay independent over the complete
quartic companion solution field. -/
theorem twelve_fifth_jets_over_quartic :
    AlgebraicIndependent quarticField fifthJetTuple := by
  apply FifthCompanionRelativeOrbit.twelve_independent fifthEmbedding
  intro σ
  obtain ⟨τ,_hτ,hq,he⟩ := every_fifth_supported σ
  let υ : Extension ≃ₐ[quarticField] Extension :=
    { τ.toRingEquiv with commutes' := fun x => hq x x.property }
  exact ⟨υ,he⟩

/-- The relative field generated by the twelve specified canonical jets. -/
def fifthJetField : IntermediateField quarticField Extension :=
  IntermediateField.adjoin quarticField (Set.range fifthJetTuple)

theorem fifthJetField_trdeg : Algebra.trdeg quarticField fifthJetField = 12 := by
  simpa only [fifthJetField,Fintype.card_prod,Fintype.card_fin,Nat.reduceMul,Nat.cast_ofNat]
    using QuarticRepresentativeDerivativeFields.independent_adjoin_trdeg
      fifthJetTuple twelve_fifth_jets_over_quartic

local instance : Algebra quarticField (MvPolynomial (Fin 3 × Fin 4) quarticField) :=
  AddMonoidAlgebra.algebra

local instance : Algebra quarticField
    (FractionRing (MvPolynomial (Fin 3 × Fin 4) quarticField)) :=
  OreLocalization.instAlgebra (R₀ := quarticField) (R := MvPolynomial (Fin 3 × Fin 4) quarticField)

/-- The twelve canonical jets give a rational presentation of their
relative field over the full quartic companion field. -/
def fifthJetRationalEquiv :
    FractionRing (MvPolynomial (Fin 3 × Fin 4) quarticField) ≃ₐ[quarticField] fifthJetField := by
  simpa only [fifthJetField] using twelve_fifth_jets_over_quartic.aevalEquivField

end
end BinomialPowerSums.QuarticFifthAugmentedRelative


-- SOURCE: BinomialPowerSums/QuarticFifthRelativeCompanionSource.lean

/-!
# The complete actual fifth derivative field in the augmented solution field

The Laurent-series field of all canonical fifth companion derivatives maps
into the actual augmented solution field. Its twelve certified generators
map to the exact companion tuple. Rational generation transfers to every
further ambient field and every larger scalar-compatible relative base.
-/

namespace BinomialPowerSums.FifthCompanionDerivativeSource

open RelativePeriodAlgebra FifthComplex
open scoped RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] FifthCompanionField.baseAlgebra FifthCompanionField.inclusionAlgebra
attribute [local instance] FifthCompanionField.baseInclusionTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 30000

local notation "Source" => FifthCompanionJets.Field
local notation "Target" => FifthCompanionField.Extension
local instance : Algebra K Source := (Source).toSubalgebra.algebra

/-- The literal coefficient realization of the complete Laurent derivative field. -/
def ambientMap : Source →ₐ[K] E :=
  (IsScalarTower.toAlgHom K L E).comp (Source).val

theorem ambientMap_candidate (p : Fin 3 × Fin 4) :
    ambientMap (FifthCompanionJets.candidateTuple p) =
      (FifthCompanionJets.allTuple p : E) :=
  (FifthCompanionJets.allTuple_coe p).symm

theorem ambientMap_mem (x : Source) : ambientMap x ∈ FifthCompanionField.field := by
  have hx : x ∈ IntermediateField.adjoin K (Set.range FifthCompanionJets.candidateTuple) := by
    rw [FifthCompanionJets.candidateTuple_generates]
    trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    rw [ambientMap_candidate]
    exact (FifthCompanionJets.allTuple p).property
  | algebraMap a =>
    rw [ambientMap.commutes]
    exact FifthCompanionField.field.algebraMap_mem a
  | add x y _ _ hx hy =>
    rw [map_add]
    exact FifthCompanionField.field.add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact FifthCompanionField.field.mul_mem hx hy
  | inv x _ hx =>
    rw [map_inv₀]
    exact FifthCompanionField.field.inv_mem hx

/-- The complete actual derivative field, inside the actual augmented field. -/
def embedding : Source →ₐ[K] Target :=
  ambientMap.codRestrict FifthCompanionField.field.toSubalgebra ambientMap_mem

theorem embedding_value (x : Source) :
    (embedding x : E) = QuarticJet.Frobenius.coefficient (x : L) := rfl

theorem embedding_candidate (p : Fin 3 × Fin 4) :
    embedding (FifthCompanionJets.candidateTuple p) = FifthCompanionJets.allTuple p :=
  Subtype.ext (ambientMap_candidate p)

theorem embedding_injective : Function.Injective embedding := embedding.injective

section RelativeGeneration

variable {B S : Type*} [Field B] [Field S] [Algebra K B] [Algebra K S]
  [Algebra B S] [IsScalarTower K B S]

/-- Rational generation persists after scalar-compatible embedding and
enlargement of the coefficient field. -/
theorem image_mem_adjoin (f : Source →ₐ[K] S) (x : Source) :
    f x ∈ IntermediateField.adjoin B
      (Set.range (fun p => f (FifthCompanionJets.candidateTuple p))) := by
  have hx : x ∈ IntermediateField.adjoin K (Set.range FifthCompanionJets.candidateTuple) := by
    rw [FifthCompanionJets.candidateTuple_generates]
    trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    exact IntermediateField.subset_adjoin B _ ⟨p,rfl⟩
  | algebraMap a =>
    rw [f.commutes,IsScalarTower.algebraMap_apply K B S]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact IntermediateField.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact IntermediateField.mul_mem _ hx hy
  | inv x _ hx =>
    rw [map_inv₀]
    exact IntermediateField.inv_mem _ hx

/-- Adjoining the full derivative-field image is exactly adjoining its
twelve specified initial coordinates over any larger coefficient field. -/
theorem image_adjoin_eq (f : Source →ₐ[K] S) :
    IntermediateField.adjoin B (Set.range f) =
      IntermediateField.adjoin B
        (Set.range (fun p => f (FifthCompanionJets.candidateTuple p))) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x,rfl⟩
    exact image_mem_adjoin f x
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    exact IntermediateField.subset_adjoin B _ ⟨FifthCompanionJets.candidateTuple p,rfl⟩

end RelativeGeneration
end
end BinomialPowerSums.FifthCompanionDerivativeSource


-- SOURCE: BinomialPowerSums/QuarticFifthRelativeAugmentedDerivativeField.lean

/-!
# Complete fifth companion derivative coordinates over the quartic field

Inside the common actual origin field, all derivatives of all three
canonical fifth-power companions generate a rational extension of transcendence
degree twelve over the complete augmented quartic solution field. Four consecutive
derivatives of each companion form a transcendence basis, with the three
starting orders chosen independently.

The source map is the literal Laurent-series coefficient inclusion into
the augmented fifth field. Thus these coordinates are the original series
in the same common origin field used for the relative Galois action.
-/

namespace BinomialPowerSums.QuarticFifthAugmentedRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix QuarticFifthAugmentedJoint
open CompanionJets Companions
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] QuarticFifthAugmentedJoint.baseAlgebra
attribute [local instance] QuarticFifthAugmentedJoint.differential
attribute [local instance] QuarticFifthAugmentedJoint.differentialAlgebra
attribute [local instance] QuarticFifthAugmentedJoint.constantAlgebra
attribute [local instance] QuarticFifthAugmentedJoint.constantTower
attribute [local instance] FifthCompanionField.baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000

local notation "Source" => FifthCompanionJets.Field
local instance : Field Extension := inferInstance
local instance : Field quarticField := inferInstance
local instance : Algebra K quarticField := quarticField.toSubalgebra.algebra
local instance : Algebra quarticField Extension := quarticField.toAlgebra
local instance : IsScalarTower K quarticField Extension :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
local instance : Algebra K Source := (Source).toSubalgebra.algebra

/-- The complete actual fifth derivative field maps into the same common
origin field as the complete quartic companion factor. -/
def fifthDerivativeEmbedding : Source →ₐ[K] Extension :=
  fifthEmbedding.comp FifthCompanionDerivativeSource.embedding

theorem fifthDerivativeEmbedding_candidate (p : Fin 3 × Fin 4) :
    fifthDerivativeEmbedding (FifthCompanionJets.candidateTuple p) = fifthJetTuple p := by
  change fifthEmbedding (FifthCompanionDerivativeSource.embedding
    (FifthCompanionJets.candidateTuple p)) = fifthEmbedding (FifthCompanionJets.allTuple p)
  rw [FifthCompanionDerivativeSource.embedding_candidate]

/-- An arbitrary derivative of a canonical fifth companion in its original
Laurent-series derivative field. -/
def sourceDerivativeJet (p : Fin 3 × ℕ) : Source :=
  ⟨derivatives (FifthCompanionJets.row p.1) p.2,
    IntermediateField.subset_adjoin K _
      ⟨FifthCompanionJets.row p.1,Set.mem_univ _,p.2,rfl⟩⟩

/-- All original fifth companion derivatives in the common actual field. -/
def fifthDerivativeJet (p : Fin 3 × ℕ) : Extension :=
  fifthDerivativeEmbedding (sourceDerivativeJet p)

theorem fifthDerivativeJet_initial (p : Fin 3 × Fin 4) :
    fifthDerivativeJet (p.1,p.2.val) = fifthJetTuple p :=
  fifthDerivativeEmbedding_candidate p

theorem fifthDerivativeJet_value (p : Fin 3 × ℕ) :
    (fifthDerivativeJet p : Ambient) = QuarticFifthJoint.Origin.copy
      (QuarticJet.Frobenius.coefficient (jet (ordinaryCompanion 5 p.1.val) p.2)) := by
  change (fifthEmbedding (FifthCompanionDerivativeSource.embedding
    (sourceDerivativeJet p)) : Ambient) = _
  rw [fifthEmbedding_value,FifthCompanionDerivativeSource.embedding_value]
  rfl

/-- Every derivative of all three canonical companions, over the full
quartic companion solution field. -/
def fifthDerivativeField : IntermediateField quarticField Extension :=
  IntermediateField.adjoin quarticField (Set.range fifthDerivativeJet)

theorem fifthDerivativeField_eq_fifthJetField :
    fifthDerivativeField = fifthJetField := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    simpa only [fifthDerivativeJet,fifthJetField,fifthDerivativeEmbedding_candidate] using
      FifthCompanionDerivativeSource.image_mem_adjoin (B := quarticField)
        fifthDerivativeEmbedding (sourceDerivativeJet p)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    rw [← fifthDerivativeJet_initial p]
    exact IntermediateField.subset_adjoin quarticField _ ⟨(p.1,p.2.val),rfl⟩

/-- The field generated by all displayed derivatives is exactly the field
generated by the image of the complete original derivative field. -/
theorem fifthDerivativeField_eq_full_image :
    fifthDerivativeField =
      IntermediateField.adjoin quarticField (Set.range fifthDerivativeEmbedding) := by
  rw [FifthCompanionDerivativeSource.image_adjoin_eq]
  simp only [fifthDerivativeEmbedding_candidate]
  exact fifthDerivativeField_eq_fifthJetField

/-- All three complete fifth companion derivative families contribute
exactly twelve relative transcendental degrees over the quartic field. -/
theorem fifthDerivativeField_trdeg :
    Algebra.trdeg quarticField fifthDerivativeField = 12 := by
  rw [fifthDerivativeField_eq_fifthJetField]
  exact fifthJetField_trdeg

/-- A shifted quartet from each canonical companion in the source field. -/
def sourceShiftedJets (k : Fin 3 → ℕ) (p : Fin 3 × Fin 4) : Source :=
  sourceDerivativeJet (p.1,k p.1+p.2.val)

theorem sourceShiftedJets_generate (k : Fin 3 → ℕ) :
    IntermediateField.adjoin K (Set.range (sourceShiftedJets k)) = ⊤ := by
  apply (Source).lift_injective
  rw [IntermediateField.lift_adjoin,← Set.range_comp,IntermediateField.lift_top]
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    exact (sourceShiftedJets k p).property
  · apply le_trans (le_of_eq FifthCompanionJets.twelve_laurent_jets_generate.symm)
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨j,i⟩,rfl⟩
    have hj := FifthCompanionShifted.jet_mem_shifted (ordinaryCompanion 5 j.val)
      ((Label.ordinary 2).companion_mem j)
      (companion_not_eventually_zero (Label.ordinary 2) j) (k j) i.val
    apply IntermediateField.adjoin.mono K _ _ (show
      Set.range (fun t : Fin 4 => jet (ordinaryCompanion 5 j.val) (k j+t.val)) ⊆
      Set.range ((Source).val ∘ sourceShiftedJets k) from ?_) hj
    rintro _ ⟨t,rfl⟩
    exact ⟨(j,t),rfl⟩

theorem fifthDerivativeEmbedding_mem_shifted (k : Fin 3 → ℕ) (x : Source) :
    fifthDerivativeEmbedding x ∈ IntermediateField.adjoin quarticField
      (Set.range (fun p : Fin 3 × Fin 4 => fifthDerivativeJet (p.1,k p.1+p.2.val))) := by
  have hx : x ∈ IntermediateField.adjoin K (Set.range (sourceShiftedJets k)) := by
    rw [sourceShiftedJets_generate]
    trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    exact IntermediateField.subset_adjoin quarticField _ ⟨p,rfl⟩
  | algebraMap a =>
    rw [fifthDerivativeEmbedding.commutes,IsScalarTower.algebraMap_apply K quarticField Extension]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact IntermediateField.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact IntermediateField.mul_mem _ hx hy
  | inv x _ hx =>
    rw [map_inv₀]
    exact IntermediateField.inv_mem _ hx

/-- Independently shifted quartets rationally recover every derivative of
all three original companions over the full quartic companion field. -/
theorem shifted_fifth_jets_generate (k : Fin 3 → ℕ) :
    IntermediateField.adjoin quarticField
      (Set.range (fun p : Fin 3 × Fin 4 => fifthDerivativeJet (p.1,k p.1+p.2.val))) =
      fifthDerivativeField := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    exact IntermediateField.subset_adjoin quarticField _ ⟨(p.1,k p.1+p.2.val),rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    exact fifthDerivativeEmbedding_mem_shifted k (sourceDerivativeJet p)

local instance : Algebra quarticField fifthDerivativeField :=
  fifthDerivativeField.toSubalgebra.algebra
local instance : FaithfulSMul quarticField fifthDerivativeField :=
  (faithfulSMul_iff_algebraMap_injective quarticField fifthDerivativeField).mpr
    (algebraMap quarticField fifthDerivativeField).injective

/-- The shifted twelve-coordinate family inside the complete relative field. -/
def shiftedFifthJets (k : Fin 3 → ℕ) (p : Fin 3 × Fin 4) : fifthDerivativeField :=
  ⟨fifthDerivativeJet (p.1,k p.1+p.2.val),
    IntermediateField.subset_adjoin quarticField _ ⟨(p.1,k p.1+p.2.val),rfl⟩⟩

theorem shiftedFifthJets_generate (k : Fin 3 → ℕ) :
    IntermediateField.adjoin quarticField (Set.range (shiftedFifthJets k)) = ⊤ := by
  apply fifthDerivativeField.lift_injective
  rw [IntermediateField.lift_adjoin,← Set.range_comp,IntermediateField.lift_top]
  exact shifted_fifth_jets_generate k

private theorem shiftedFifthJets_algebraic (k : Fin 3 → ℕ) :
    Algebra.IsAlgebraic (Algebra.adjoin quarticField (Set.range (shiftedFifthJets k)))
      fifthDerivativeField := by
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin quarticField (Set.range (shiftedFifthJets k)) := by
    rw [shiftedFifthJets_generate]
    exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (A := fifthDerivativeField)
    (⟨x,hx⟩ : IntermediateField.adjoin quarticField (Set.range (shiftedFifthJets k)))

/-- Every choice of the three starting orders gives a complete relative
transcendence basis of the original fifth companion derivative field. -/
theorem shiftedFifthJets_transcendenceBasis (k : Fin 3 → ℕ) :
    IsTranscendenceBasis quarticField (shiftedFifthJets k) := by
  let := shiftedFifthJets_algebraic k
  apply Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite quarticField
    (shiftedFifthJets k)
  simp [fifthDerivativeField_trdeg]

theorem twelve_shifted_fifth_jets_over_quartic (k : Fin 3 → ℕ) :
    AlgebraicIndependent quarticField
      (fun p : Fin 3 × Fin 4 => fifthDerivativeJet (p.1,k p.1+p.2.val)) :=
  (shiftedFifthJets_transcendenceBasis k).1.map'
    (f := fifthDerivativeField.val) fifthDerivativeField.val.injective

local instance : Algebra quarticField (MvPolynomial (Fin 3 × Fin 4) quarticField) :=
  AddMonoidAlgebra.algebra

local instance : Algebra quarticField
    (FractionRing (MvPolynomial (Fin 3 × Fin 4) quarticField)) :=
  OreLocalization.instAlgebra (R₀ := quarticField)
    (R := MvPolynomial (Fin 3 × Fin 4) quarticField)

/-- Rational coordinates for all fifth companion derivatives over the
quartic field, using independently shifted quartets. -/
def fifthDerivativeFieldRationalEquiv (k : Fin 3 → ℕ) :
    FractionRing (MvPolynomial (Fin 3 × Fin 4) quarticField) ≃ₐ[quarticField]
      fifthDerivativeField :=
  (twelve_shifted_fifth_jets_over_quartic k).aevalEquivField.trans
    (IntermediateField.equivOfEq (shifted_fifth_jets_generate k))

section DifferentialClosure

attribute [local instance] QuarticFifthJoint.Origin.differential
local instance : Differential L := ⟨laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem fifthDerivativeJet_derivative (p : Fin 3 × ℕ) :
    (fifthDerivativeJet p)′ = fifthDerivativeJet (p.1,p.2+1) := by
  apply Subtype.ext
  change (fifthDerivativeJet p : Ambient)′ =
    (fifthDerivativeJet (p.1,p.2+1) : Ambient)
  rw [fifthDerivativeJet_value,fifthDerivativeJet_value,
    QuarticFifthJoint.Origin.copy_differential]
  congr 1
  change QuarticJet.Frobenius.logDerivative
    (QuarticJet.Frobenius.coefficient (jet (ordinaryCompanion 5 p.1.val) p.2)) = _
  rw [QuarticJet.Frobenius.logDerivative,FormalLog.derivative_coefficient]
  exact congrArg QuarticJet.Frobenius.coefficient (laurentD_jet _ _)

/-- The complete quartic base remains closed under the actual common
derivation in the larger origin field. -/
theorem quarticField_derivative (x : Extension) (hx : x ∈ quarticField) :
    x′ ∈ quarticField := by
  refine CompanionJets.deriv_adjoin_mem Differential.deriv
    (fun a : K => ⟨a′,deriv_algebraMap a⟩) (le_refl quarticField) ?_ hx
  rintro _ ⟨i,rfl⟩
  apply IntermediateField.algebra_adjoin_le_adjoin K _
  exact derivative_mem_solutionRing QuarticCompanionAffine.augmentedMatrix quarticUnit
    quarticUnit_equation _ (coordinate_mem_solutionRing quarticUnit i)

/-- The rationally generated relative field contains the derivatives of
all its elements, with the same ambient differential structure. -/
theorem fifthDerivativeField_derivative (x : Extension) (hx : x ∈ fifthDerivativeField) :
    x′ ∈ fifthDerivativeField := by
  refine CompanionJets.deriv_adjoin_mem Differential.deriv
    (fun a : quarticField => ⟨⟨(a : Extension)′,quarticField_derivative a a.property⟩,rfl⟩)
    (le_refl fifthDerivativeField) ?_ hx
  rintro _ ⟨p,rfl⟩
  rw [fifthDerivativeJet_derivative]
  exact IntermediateField.subset_adjoin quarticField _ ⟨(p.1,p.2+1),rfl⟩

end DifferentialClosure

end
end BinomialPowerSums.QuarticFifthAugmentedRelative


-- SOURCE: BinomialPowerSums/QuarticFifthRelativeSeventeenJets.lean

/-!
# Seventeen actual canonical derivatives for the ordinary quartic and fifth powers

The two quartic seed jets and three quartic companion jets lie in the
complete quartic factor. The twelve fifth companion jets are independent
over that factor. Their union is therefore algebraically independent,
with every coordinate identified with the literal original Laurent series.
-/

namespace BinomialPowerSums.QuarticFifthAugmentedRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix CompanionJets Companions
open QuarticFifthAugmentedJoint
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] QuarticFifthJoint.Origin.algebra
attribute [local instance] QuarticFifthAugmentedJoint.baseAlgebra
attribute [local instance] QuarticFifthAugmentedJoint.inclusionAlgebra
attribute [local instance] QuarticFifthAugmentedJoint.baseInclusionTower
attribute [local instance] FifthCompanionField.baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000

local instance : Algebra K quarticField := quarticField.toSubalgebra.algebra
local instance : Algebra quarticField Extension := quarticField.toAlgebra
local instance : IsScalarTower K quarticField Extension :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
local instance : Algebra K (jetField QuarticJet.labels) :=
  (jetField QuarticJet.labels).toSubalgebra.algebra
local instance : CharZero E :=
  charZero_of_injective_algebraMap (algebraMap ℂ E).injective

abbrev QuarticJetIndex := Fin 2 ⊕ Fin 3
abbrev MixedJetIndex := (Fin 3 × Fin 4) ⊕ QuarticJetIndex
abbrev QuarticOriginRing := QuarticCompanionFifthTransport.Origin.QuarticRing

/-- The prescribed initial quartic seed and positive-companion derivatives. -/
def quarticLaurentTuple : QuarticJetIndex → L :=
  Sum.elim (fun i => jet (ordinaryCompanion 4 0) i.val)
    (fun i => jet (ordinaryCompanion 4 1) i.val)

private def quarticPrescribedIndex : QuarticJetIndex → JetIndex QuarticJet.labels
  | .inl i => ⟨⟨⟨Label.ordinary 1,rfl⟩,⟨0,by decide⟩⟩,
      ⟨i.val,by change i.val < 2; exact i.isLt⟩⟩
  | .inr i => ⟨⟨⟨Label.ordinary 1,rfl⟩,⟨1,by decide⟩⟩,
      ⟨i.val,by change i.val < 3; exact i.isLt⟩⟩

private theorem quarticPrescribedIndex_injective : Function.Injective quarticPrescribedIndex := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      congr 1
      exact Fin.ext (congrArg (fun p : JetIndex QuarticJet.labels => p.2.val) h)
    | inr j =>
      have he := congrArg (fun p : JetIndex QuarticJet.labels => p.1.2.val) h
      change (0 : ℕ) = 1 at he
      omega
  | inr i =>
    cases b with
    | inl j =>
      have he := congrArg (fun p : JetIndex QuarticJet.labels => p.1.2.val) h
      change (1 : ℕ) = 0 at he
      omega
    | inr j =>
      congr 1
      exact Fin.ext (congrArg (fun p : JetIndex QuarticJet.labels => p.2.val) h)

theorem quarticLaurentTuple_independent : AlgebraicIndependent K quarticLaurentTuple := by
  have h := (QuarticJet.transcendence_basis.1.map'
    (f := (jetField QuarticJet.labels).val) Subtype.val_injective).comp
      quarticPrescribedIndex quarticPrescribedIndex_injective
  convert h using 1
  funext p
  cases p <;> rfl

private theorem quartic_complexJet_eq (n : ℕ) :
    QuarticComplex.complexJet n = jet (ordinaryCompanion 4 0) n := by
  unfold QuarticComplex.complexJet QuarticComplex.complexSeed jet
  congr 2
  ext k
  simp [QuarticJet.primary,ordinaryCompanion_zero]

private theorem quartic_seed_column (i : Fin 3) :
    QuarticSolutionField.ambientMatrix i 2 =
      2*QuarticJet.Frobenius.coefficient (jet (ordinaryCompanion 4 0) i.val) := by
  change QuarticComplex.basisFunctionals 2 (Pi.single i 1) = _
  rw [QuarticComplex.topFunctional_value,QuarticComplex.seedMap_single,quartic_complexJet_eq]

/-- The original seed column, with its certified factor two removed. -/
def quarticOriginSeedJet (i : Fin 2) : QuarticOriginRing :=
  algebraMap K QuarticOriginRing (1/2) *
    (ringMatrix (K := K) QuarticCompanionFifthJoint.Origin.quarticUnit).val
      (.inl i.castSucc) (.inl 2)

theorem quarticOriginSeedJet_value (i : Fin 2) :
    (quarticOriginSeedJet i : QuarticFifthJoint.Origin.Ambient) =
      QuarticFifthJoint.Origin.copy
        (QuarticJet.Frobenius.coefficient (jet (ordinaryCompanion 4 0) i.val)) := by
  calc
    (quarticOriginSeedJet i : QuarticFifthJoint.Origin.Ambient) =
      QuarticFifthJoint.Origin.copy ((algebraMap K E (1/2)) *
        QuarticSolutionField.ambientMatrix i.castSucc 2) := by
          rw [map_mul,QuarticFifthJoint.Origin.copy.commutes]
          rfl
    _ = _ := by
      congr 1
      rw [quartic_seed_column]
      norm_num [map_div₀,map_ofNat,← mul_assoc]

def quarticOriginTuple : QuarticJetIndex → QuarticOriginRing :=
  Sum.elim quarticOriginSeedJet
    (fun i => QuarticCompanionFifthTransport.Origin.actualJet i.val)

/-- The actual quartic initial coordinates in the common origin field. -/
def quarticJetTuple (p : QuarticJetIndex) : Extension :=
  oldRingMap (QuarticCompanionFifthTransport.Origin.quarticInclusion (quarticOriginTuple p))

theorem quarticJetTuple_mem (p : QuarticJetIndex) : quarticJetTuple p ∈ quarticField :=
  actual_quartic_factor_mem (quarticOriginTuple p)

theorem quarticJetTuple_value (p : QuarticJetIndex) :
    (quarticJetTuple p : QuarticFifthJoint.Origin.Ambient) =
      QuarticFifthJoint.Origin.copy (QuarticJet.Frobenius.coefficient (quarticLaurentTuple p)) := by
  cases p with
  | inl i => exact quarticOriginSeedJet_value i
  | inr i => rfl

def laurentToCommon : L →ₐ[K] QuarticFifthJoint.Origin.Ambient :=
  QuarticFifthJoint.Origin.copy.comp (IsScalarTower.toAlgHom K L E)

theorem quarticJetTuple_independent : AlgebraicIndependent K quarticJetTuple := by
  apply AlgebraicIndependent.of_comp QuarticFifthAugmentedJoint.field.val
  have h := quarticLaurentTuple_independent.map'
    (f := laurentToCommon) laurentToCommon.injective
  convert h using 1
  funext p
  exact quarticJetTuple_value p

/-- Twelve fifth-power coordinates followed by the five quartic coordinates. -/
def mixedJetTuple : MixedJetIndex → Extension := Sum.elim fifthJetTuple quarticJetTuple

/-- All seventeen prescribed initial derivatives of the two complete
ordinary companion families are jointly algebraically independent. -/
theorem seventeen_jets_independent : AlgebraicIndependent K mixedJetTuple := by
  apply quarticJetTuple_independent.sumElim_of_tower (S := quarticField)
    (y := fifthJetTuple) _ twelve_fifth_jets_over_quartic
  rintro _ ⟨p,rfl⟩
  exact ⟨⟨quarticJetTuple p,quarticJetTuple_mem p⟩,rfl⟩

def mixedJetField : IntermediateField K Extension :=
  IntermediateField.adjoin K (Set.range mixedJetTuple)

theorem mixedJetField_trdeg : Algebra.trdeg K mixedJetField = 17 := by
  simpa only [mixedJetField,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Nat.reduceAdd,Nat.reduceMul,Nat.cast_ofNat] using
      QuarticRepresentativeDerivativeFields.independent_adjoin_trdeg
        mixedJetTuple seventeen_jets_independent

local instance : Algebra K (FractionRing (MvPolynomial MixedJetIndex K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial MixedJetIndex K)

def mixedJetRationalEquiv :
    FractionRing (MvPolynomial MixedJetIndex K) ≃ₐ[K] mixedJetField := by
  simpa only [mixedJetField] using seventeen_jets_independent.aevalEquivField

/-- The same seventeen coordinates in their original Laurent-series realization. -/
def mixedLaurentTuple : MixedJetIndex → L :=
  Sum.elim (fun p => jet (ordinaryCompanion 5 p.1.val) p.2.val) quarticLaurentTuple

theorem mixedJetTuple_value (p : MixedJetIndex) :
    (mixedJetTuple p : QuarticFifthJoint.Origin.Ambient) =
      laurentToCommon (mixedLaurentTuple p) := by
  cases p with
  | inl p =>
    change (fifthEmbedding (FifthCompanionJets.allTuple p) :
      QuarticFifthJoint.Origin.Ambient) = _
    rw [fifthEmbedding_value,FifthCompanionJets.allTuple_coe]
    rfl
  | inr p => exact quarticJetTuple_value p

/-- The mixed ordinary quartic/fifth assertion concerns the literal
original generating-series derivatives, through an injective realization. -/
theorem seventeen_laurent_jets_independent : AlgebraicIndependent K mixedLaurentTuple := by
  apply AlgebraicIndependent.of_comp laurentToCommon
  have h := seventeen_jets_independent.map'
    (f := QuarticFifthAugmentedJoint.field.val) Subtype.val_injective
  convert h using 1
  funext p
  exact (mixedJetTuple_value p).symm

end
end BinomialPowerSums.QuarticFifthAugmentedRelative


-- SOURCE: BinomialPowerSums/QuarticFifthRelativeMixedDerivativeField.lean

/-!
# The complete ordinary quartic/fifth derivative field has degree seventeen

The prescribed two quartic seed jets, three quartic companion jets and
three fifth-power quartets rationally generate every derivative in both
canonical families. Their simultaneous independence gives the exact
complete mixed derivative field and its rational presentation.
-/

namespace BinomialPowerSums.QuarticFifthAugmentedRelative

open RelativePeriodAlgebra FifthComplex CompanionJets Companions
open scoped LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 30000

/-- The prescribed five quartic coordinates generate all quartic derivatives. -/
theorem quarticLaurentTuple_generates :
    IntermediateField.adjoin K (Set.range quarticLaurentTuple) =
      jetField QuarticJet.labels := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    cases p with
    | inl i =>
      exact IntermediateField.subset_adjoin K _
        ⟨⟨⟨Label.ordinary 1,rfl⟩,⟨0,by decide⟩⟩,Set.mem_univ _,i.val,rfl⟩
    | inr i =>
      exact IntermediateField.subset_adjoin K _
        ⟨⟨⟨Label.ordinary 1,rfl⟩,⟨1,by decide⟩⟩,Set.mem_univ _,i.val,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨⟨l,hl⟩,j⟩,_,n,rfl⟩
    have he : l = Label.ordinary 1 := hl
    subst l
    have hm := QuarticJet.initial_mem (Label.ordinary 1)
      (by simp [QuarticJet.triple]) j n
    apply IntermediateField.adjoin.mono K _ _ (show
      Set.range (fun i : Fin ((Label.ordinary 1).depth j) =>
        jet ((Label.ordinary 1).companion j) i.val) ⊆ Set.range quarticLaurentTuple from ?_) hm
    rintro _ ⟨i,rfl⟩
    change Fin 2 at j
    fin_cases j
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr i,rfl⟩

/-- The actual Laurent-series field containing every derivative of every
canonical companion of the ordinary fourth and fifth powers. -/
def mixedDerivativeField : IntermediateField K L :=
  FifthCompanionJets.Field ⊔ jetField QuarticJet.labels

local instance : Algebra K mixedDerivativeField := mixedDerivativeField.toSubalgebra.algebra

/-- The seventeen prescribed original derivatives generate the full mixed
canonical derivative field rationally. -/
theorem mixedLaurentTuple_generates :
    IntermediateField.adjoin K (Set.range mixedLaurentTuple) = mixedDerivativeField := by
  rw [mixedLaurentTuple,Set.Sum.elim_range,IntermediateField.adjoin_union,
    FifthCompanionJets.twelve_laurent_jets_generate,quarticLaurentTuple_generates]
  rfl

/-- Exact transcendence degree for the complete ordinary quartic/fifth collection. -/
theorem mixedDerivativeField_trdeg : Algebra.trdeg K mixedDerivativeField = 17 := by
  rw [← mixedLaurentTuple_generates]
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Nat.reduceAdd,Nat.reduceMul,Nat.cast_ofNat] using
      QuarticRepresentativeDerivativeFields.independent_adjoin_trdeg
        mixedLaurentTuple seventeen_laurent_jets_independent

local instance : Algebra K (FractionRing (MvPolynomial MixedJetIndex K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial MixedJetIndex K)

/-- The complete mixed derivative field is rational in exactly the
seventeen specified original initial derivatives. -/
def mixedDerivativeRationalEquiv :
    FractionRing (MvPolynomial MixedJetIndex K) ≃ₐ[K] mixedDerivativeField :=
  seventeen_laurent_jets_independent.aevalEquivField.trans
    (IntermediateField.equivOfEq mixedLaurentTuple_generates)

end
end BinomialPowerSums.QuarticFifthAugmentedRelative


-- SOURCE: BinomialPowerSums/QuarticFifthRelativeMixedDerivativeIncrements.lean

/-!
# Exact successive degrees for the complete ordinary quartic/fifth collection

Every ordering of the five canonical rows has the prescribed increments:
four for each fifth-power companion, two for the quartic seed, and three
for the quartic positive companion. The proof uses the jointly independent
seventeen initial jets and the separate rational generation of every row.
-/

namespace BinomialPowerSums.QuarticFifthAugmentedRelative

open RelativePeriodAlgebra FifthComplex CompanionJets Companions
open scoped LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

abbrev MixedRow := Fin 3 ⊕ Fin 2

def mixedRows : MixedRow → ℕ → L :=
  Sum.elim (fun j n => jet (ordinaryCompanion 5 j.val) n)
    (fun j n => jet (ordinaryCompanion 4 j.val) n)

def mixedRowLength : MixedRow → ℕ
  | .inl _ => 4
  | .inr j => Fin.cases 2 (fun _ => 3) j

private def mixedInitialIndex (z : Σ r, Fin (mixedRowLength r)) : MixedJetIndex := by
  rcases z with ⟨r,k⟩
  cases r with
  | inl j => exact .inl (j,k)
  | inr j =>
    cases j using Fin.cases with
    | zero => exact .inr (.inl k)
    | succ j => exact .inr (.inr k)

private def mixedInitialRow : MixedJetIndex → Σ r, Fin (mixedRowLength r)
  | .inl (j,k) => ⟨.inl j,k⟩
  | .inr (.inl k) => ⟨.inr 0,k⟩
  | .inr (.inr k) => ⟨.inr 1,k⟩

private theorem mixedInitialIndex_leftInverse :
    Function.LeftInverse mixedInitialRow mixedInitialIndex := by
  rintro ⟨r,k⟩
  cases r with
  | inl j => rfl
  | inr j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl

private theorem mixedInitialIndex_value (z : Σ r, Fin (mixedRowLength r)) :
    mixedLaurentTuple (mixedInitialIndex z) = mixedRows z.1 z.2.val := by
  rcases z with ⟨r,k⟩
  cases r with
  | inl j => rfl
  | inr j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl

theorem mixedInitialBlocks_independent :
    AlgebraicIndependent K (fun z : Σ r, Fin (mixedRowLength r) => mixedRows z.1 z.2.val) := by
  have h := seventeen_laurent_jets_independent.comp mixedInitialIndex
    mixedInitialIndex_leftInverse.injective
  convert h using 1
  funext z
  exact (mixedInitialIndex_value z).symm

theorem mixedRows_generate (r : MixedRow) (n : ℕ) :
    mixedRows r n ∈ IntermediateField.adjoin K
      (Set.range (fun i : Fin (mixedRowLength r) => mixedRows r i.val)) := by
  cases r with
  | inl j =>
    simpa only [mixedRows,mixedRowLength,Sum.elim_inl,Nat.zero_add] using
      FifthCompanionShifted.jet_mem_shifted (ordinaryCompanion 5 j.val)
        ((Label.ordinary 2).companion_mem j)
        (companion_not_eventually_zero (Label.ordinary 2) j) 0 n
  | inr j =>
    cases j using Fin.cases with
    | zero =>
      exact QuarticJet.initial_mem (Label.ordinary 1)
        (by simp [QuarticJet.triple]) (0 : Fin 2) n
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact QuarticJet.initial_mem (Label.ordinary 1)
        (by simp [QuarticJet.triple]) (1 : Fin 2) n

/-- Every ordering has exact successive degrees four, four, four, two,
and three for the indicated canonical rows. No injectivity assumption on
the ordering is required for these individual relative-degree equalities. -/
theorem mixed_derivative_increments (ord : MixedRow → ℕ) :
    Increments K mixedRows ord mixedRowLength :=
  increments_of_independent_initials mixedRows mixedRowLength
    mixedInitialBlocks_independent mixedRows_generate ord

end
end BinomialPowerSums.QuarticFifthAugmentedRelative
