import BinomialPowerSums.QuarticFifthRelativeCore
import BinomialPowerSums.QuarticCompanionFifthRelativeField

/-! # The actual augmented quartic factor in the joint fifth field -/

namespace BinomialPowerSums.QuarticCompanionFifthRelative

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
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
set_option backward.isDefEq.respectTransparency false

local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩

abbrev QuarticRing := solutionRing (K := K) QuarticCompanionAffine.Conifold.fundamentalUnit

theorem quarticOriginal_equation :
    derivative QuarticCompanionAffine.Conifold.fundamentalUnit.val =
      QuarticCompanionAffine.augmentedMatrix.map (algebraMap K ConifoldField.Field) *
        QuarticCompanionAffine.Conifold.fundamentalUnit.val :=
  QuarticCompanionAffine.Conifold.equation

@[instance_reducible] def quarticRingDifferential : Differential QuarticRing :=
  DifferentialMatrix.ringDifferential QuarticCompanionAffine.augmentedMatrix
    QuarticCompanionAffine.Conifold.fundamentalUnit quarticOriginal_equation

attribute [local instance] quarticRingDifferential

def quarticRingMap : QuarticRing →ₐ[K] Ring :=
  Subalgebra.inclusion (solutionRing_directSum_left
    QuarticCompanionAffine.Conifold.fundamentalUnit FifthConifoldComplex.fundamentalUnit)

theorem quarticRingMap_differential (x : QuarticRing) :
    quarticRingMap x′ = (quarticRingMap x)′ :=
  subalgebra_inclusion_differential QuarticRing Ring
    (solutionRing_derivative_coe QuarticCompanionAffine.augmentedMatrix
      QuarticCompanionAffine.Conifold.fundamentalUnit quarticOriginal_equation)
    (solutionRing_derivative_coe QuarticCompanionFifthJoint.systemMatrix
      QuarticCompanionFifthJoint.Conifold.fundamentalUnit QuarticCompanionFifthJoint.Conifold.equation)
    (solutionRing_directSum_left QuarticCompanionAffine.Conifold.fundamentalUnit
      FifthConifoldComplex.fundamentalUnit) x

def quarticToFraction : QuarticRing →ₐ[K] Extension :=
  (DifferentialFraction.inclusion (K := K) (R := Ring)).comp quarticRingMap

theorem quarticToFraction_differential (x : QuarticRing) :
    quarticToFraction x′ = (quarticToFraction x)′ := by
  change algebraMap Ring Extension (quarticRingMap x′) =
    (algebraMap Ring Extension (quarticRingMap x))′
  rw [DifferentialFraction.derivative_algebraMap,quarticRingMap_differential]

def quarticUnit : (Matrix QuarticCompanionAffine.Index QuarticCompanionAffine.Index Extension)ˣ :=
  mapUnit quarticToFraction.toRingHom (ringMatrix (K := K) QuarticCompanionAffine.Conifold.fundamentalUnit)

theorem quarticUnit_equation : derivative quarticUnit.val =
    QuarticCompanionAffine.augmentedMatrix.map (algebraMap K Extension)*quarticUnit.val := by
  rw [quarticUnit,mapUnit_val,
    derivative_map quarticToFraction.toRingHom (fun x => (quarticToFraction_differential x).symm),
    ringMatrix_equation QuarticCompanionAffine.augmentedMatrix
      QuarticCompanionAffine.Conifold.fundamentalUnit quarticOriginal_equation]
  change quarticToFraction.toRingHom.mapMatrix (_*_) = _
  rw [map_mul]
  congr 1
  ext i j
  exact quarticToFraction.commutes (QuarticCompanionAffine.augmentedMatrix i j)

/-- The complete augmented quartic solution algebra in the joint field. -/
def quarticAlgebra : Subalgebra K Extension := solutionRing (K := K) quarticUnit

/-- The complete augmented quartic solution field in the joint field. -/
def quarticField : IntermediateField K Extension :=
  IntermediateField.adjoin K (Set.range (coordinates quarticUnit))

def IsDifferential (τ : Extension ≃ₐ[K] Extension) : Prop :=
  ∀ x, τ x′ = (τ x)′

def FixesQuartic (τ : Extension ≃ₐ[K] Extension) : Prop :=
  ∀ x ∈ quarticAlgebra, τ x = x

def Intertwines (τ : Extension ≃ₐ[K] Extension) (σ : FifthSolutionField.Automorphism) : Prop :=
  ∀ x, τ (fifthEmbedding x) = fifthEmbedding (σ.val x)

theorem differential_mul {τ υ : Extension ≃ₐ[K] Extension}
    (hτ : IsDifferential τ) (hυ : IsDifferential υ) : IsDifferential (τ*υ) := by
  intro x
  change τ (υ x′) = (τ (υ x))′
  rw [hυ,hτ]

theorem differential_inv {τ : Extension ≃ₐ[K] Extension}
    (hτ : IsDifferential τ) : IsDifferential τ⁻¹ := by
  intro x
  have h := congrArg τ.symm (hτ (τ.symm x))
  simpa only [AlgEquiv.aut_inv,AlgEquiv.apply_symm_apply,AlgEquiv.symm_apply_apply] using h.symm

theorem intertwines_mul {τ υ : Extension ≃ₐ[K] Extension}
    {σ ρ : FifthSolutionField.Automorphism}
    (hτ : Intertwines τ σ) (hυ : Intertwines υ ρ) : Intertwines (τ*υ) (σ*ρ) := by
  intro x
  change τ (υ (fifthEmbedding x)) = fifthEmbedding (σ.val (ρ.val x))
  rw [hυ,hτ]

theorem intertwines_inv {τ : Extension ≃ₐ[K] Extension}
    {σ : FifthSolutionField.Automorphism} (hτ : Intertwines τ σ) :
    Intertwines τ⁻¹ σ⁻¹ := by
  intro x
  apply τ.injective
  change τ (τ.symm (fifthEmbedding x)) = τ (fifthEmbedding (σ.val.symm x))
  rw [τ.apply_symm_apply,hτ,σ.val.apply_symm_apply]

theorem quartic_stable (τ : Extension ≃ₐ[K] Extension) (hτ : IsDifferential τ)
    (x : Extension) (hx : x ∈ quarticAlgebra) : τ x ∈ quarticAlgebra := by
  have he := differential_solutionRing_map_eq constants QuarticCompanionAffine.augmentedMatrix
    quarticUnit quarticUnit_equation τ hτ
  have hm : τ x ∈ (solutionRing (K := K) quarticUnit).map τ.toAlgHom :=
    Subalgebra.mem_map.mpr ⟨x,hx,rfl⟩
  rwa [he] at hm

theorem fixesQuartic_field {τ : Extension ≃ₐ[K] Extension} (hτ : FixesQuartic τ)
    (x : Extension) (hx : x ∈ quarticField) : τ x = x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hτ x (Algebra.subset_adjoin hx)
  | algebraMap a => exact τ.commutes a
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,hx,hy]
  | inv x _ hx => rw [map_inv₀,hx]

/-- Fifth automorphisms with an actual lift fixing the complete quartic factor. -/
def supported : Subgroup FifthSolutionField.Automorphism where
  carrier := {σ | ∃ τ : Extension ≃ₐ[K] Extension,
    IsDifferential τ ∧ FixesQuartic τ ∧ Intertwines τ σ}
  one_mem' := ⟨1,(fun _ => rfl),(fun _ _ => rfl),(fun _ => rfl)⟩
  mul_mem' := by
    rintro σ ρ ⟨τ,hτ,hqτ,heτ⟩ ⟨υ,hυ,hqυ,heυ⟩
    refine ⟨τ*υ,differential_mul hτ hυ,?_,intertwines_mul heτ heυ⟩
    intro x hx
    change τ (υ x) = x
    rw [hqυ x hx,hqτ x hx]
  inv_mem' := by
    rintro σ ⟨τ,hτ,hqτ,heτ⟩
    refine ⟨τ⁻¹,differential_inv hτ,?_,intertwines_inv heτ⟩
    intro x hx
    exact (congrArg τ.symm (hqτ x hx)).symm.trans (τ.symm_apply_apply x)

/-- Conjugation by an arbitrary fifth automorphism preserves the actual
relative image, since its joint lift preserves the quartic solution algebra. -/
theorem supported_conjugate (σ ρ : FifthSolutionField.Automorphism)
    (hρ : ρ ∈ supported) : σ*ρ*σ⁻¹ ∈ supported := by
  obtain ⟨τ,hτ,hqτ,heτ⟩ := hρ
  obtain ⟨υ,hυ,heυ⟩ := exists_fifth_extension σ
  refine ⟨υ*τ*υ⁻¹,differential_mul (differential_mul hυ hτ) (differential_inv hυ),?_,
    intertwines_mul (intertwines_mul heυ heτ) (intertwines_inv heυ)⟩
  intro x hx
  change υ (τ (υ.symm x)) = x
  rw [hqτ _ (quartic_stable υ⁻¹ (differential_inv hυ) x hx),υ.apply_symm_apply]

end
end BinomialPowerSums.QuarticCompanionFifthRelative
