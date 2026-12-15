import BinomialPowerSums.QuarticCompanionFifthOriginBridgeContinuation
import BinomialPowerSums.FifthCompanionFieldActions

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
