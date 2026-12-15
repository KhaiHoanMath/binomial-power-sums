import BinomialPowerSums.FifthCompanionTranscendenceBasis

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
