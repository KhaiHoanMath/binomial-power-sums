import BinomialPowerSums.QuarticCompanionFifthRelativeStabilizer

/-!
# Transporting the actual quartic companion factor

The joint differential comparison transports the complete augmented
quartic factor onto its conifold counterpart. The proof compares full
fundamental matrices by a constant transition matrix. It does not require
the comparison to preserve a chosen particular column.

In particular every derivative of the original canonical quartic companion
has an explicit image in the relative quartic base field.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

variable {C K S n : Type*} [Field C] [Field K] [Field S]
  [Algebra C K] [Algebra K S] [Algebra C S] [IsScalarTower C K S]
  [Differential S] [Fintype n] [DecidableEq n]

/-- Complete fundamental matrices of the same equation generate the same
solution ring when all constants of the ambient field lie in the base. -/
theorem solutionRing_eq_of_same_system
    (hc : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (A : Matrix n n K) (Y Z : (Matrix n n S)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K S) * Y.val)
    (hZ : derivative Z.val = A.map (algebraMap K S) * Z.val) :
    solutionRing (K := K) Y = solutionRing (K := K) Z := by
  let M := Z⁻¹ * Y
  have hM : derivative M.val = 0 := transition_horizontal Z Y _ hZ hY
  have hm : ∀ i, ∃ a : K, coordinates M i = algebraMap K S a := by
    intro i
    obtain ⟨c,he⟩ := hc (coordinates M i) (coordinates_horizontal M hM i)
    exact ⟨algebraMap C K c, he.trans (IsScalarTower.algebraMap_apply C K S c)⟩
  have hYM : Y = Z * M := by dsimp [M]; group
  rw [hYM, solutionRing_mul_eq Z M hm]

/-- A differential map from a generated fundamental ring has as its
range the ring of any complete target system for the same equation. -/
theorem solutionRing_range_eq_of_same_system
    {R : Type*} [CommRing R] [Algebra K R] [Differential R]
    (hc : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (A : Matrix n n K) (Y : (Matrix n n R)ˣ) (Z : (Matrix n n S)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K R) * Y.val)
    (hZ : derivative Z.val = A.map (algebraMap K S) * Z.val)
    (hgen : Algebra.adjoin K (Set.range (coordinates Y)) = ⊤)
    (f : R →ₐ[K] S) (hf : ∀ a, f a′ = (f a)′) :
    f.range = solutionRing (K := K) Z := by
  have hW : derivative (mapUnit f.toRingHom Y).val =
      A.map (algebraMap K S) * (mapUnit f.toRingHom Y).val := by
    rw [mapUnit_val, derivative_map f.toRingHom (fun a => (hf a).symm), hY]
    change f.toRingHom.mapMatrix (_ * _) = _
    rw [map_mul]
    congr 1
    ext i j
    exact f.commutes (A i j)
  calc
    f.range = (⊤ : Subalgebra K R).map f := (Algebra.map_top f).symm
    _ = (solutionRing (K := K) Y).map f := by rw [solutionRing, hgen]
    _ = solutionRing (K := K) (mapUnit f.toRingHom Y) := image_solutionRing f Y
    _ = solutionRing (K := K) Z := solutionRing_eq_of_same_system hc A _ Z hW hZ

end
end BinomialPowerSums.DifferentialMatrix

namespace BinomialPowerSums.QuarticCompanionFifthTransport

open RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false

namespace Origin

open QuarticFifthJoint.Origin
attribute [local instance] algebra constantAlgebra differential differentialAlgebra constantTower
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Origin.ringDifferential

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

abbrev Ring := QuarticCompanionFifthJoint.Origin.Ring
abbrev QuarticRing := solutionRing (K := K) QuarticCompanionFifthJoint.Origin.quarticUnit

@[instance_reducible] def quarticDifferential : Differential QuarticRing :=
  DifferentialMatrix.ringDifferential QuarticCompanionAffine.augmentedMatrix
    QuarticCompanionFifthJoint.Origin.quarticUnit
    QuarticCompanionFifthJoint.Origin.quartic_equation

attribute [local instance] quarticDifferential

/-- The complete augmented origin factor is included in the joint ring. -/
def quarticInclusion : QuarticRing →ₐ[K] Ring :=
  Subalgebra.inclusion (solutionRing_directSum_left
    QuarticCompanionFifthJoint.Origin.quarticUnit QuarticFifthJoint.Origin.fifthUnit)

theorem quarticInclusion_injective : Function.Injective quarticInclusion :=
  Subalgebra.inclusion_injective _

theorem quarticInclusion_differential (a : QuarticRing) :
    quarticInclusion a′ = (quarticInclusion a)′ :=
  subalgebra_inclusion_differential QuarticRing Ring
    (solutionRing_derivative_coe QuarticCompanionAffine.augmentedMatrix
      QuarticCompanionFifthJoint.Origin.quarticUnit
      QuarticCompanionFifthJoint.Origin.quartic_equation)
    (solutionRing_derivative_coe QuarticCompanionFifthJoint.systemMatrix
      QuarticCompanionFifthJoint.Origin.fundamentalUnit
      QuarticCompanionFifthJoint.Origin.equation)
    (solutionRing_directSum_left
      QuarticCompanionFifthJoint.Origin.quarticUnit QuarticFifthJoint.Origin.fifthUnit) a

theorem actualJet_mem (n : ℕ) :
    copy (QuarticCompanionAffine.originCompanionJet n) ∈ QuarticRing := by
  have h : copy (QuarticCompanionAffine.originCompanionJet n) ∈
      (solutionRing (K := K) QuarticCompanionAffine.originUnit).map copy :=
    Subalgebra.mem_map.mpr ⟨QuarticCompanionAffine.originCompanionJet n,
      QuarticCompanionAffine.originCompanionJet_mem_solutionRing n, rfl⟩
  rw [image_solutionRing] at h
  exact h

/-- The original canonical companion derivative, as an element of its
complete augmented origin solution ring. -/
def actualJet (n : ℕ) : QuarticRing :=
  ⟨copy (QuarticCompanionAffine.originCompanionJet n), actualJet_mem n⟩

theorem actualJet_value (n : ℕ) :
    (actualJet n : Ambient) = copy (QuarticCompanionAffine.originCompanionJet n) := rfl

theorem actualJet_derivative (n : ℕ) : (actualJet n)′ = actualJet (n+1) := by
  apply Subtype.ext
  calc
    (((actualJet n)′ : QuarticRing) : Ambient) = ((actualJet n : QuarticRing) : Ambient)′ :=
      solutionRing_derivative_coe QuarticCompanionAffine.augmentedMatrix
        QuarticCompanionFifthJoint.Origin.quarticUnit
        QuarticCompanionFifthJoint.Origin.quartic_equation (actualJet n)
    _ = ((actualJet (n+1) : QuarticRing) : Ambient) := by
      rw [actualJet_value, actualJet_value, copy_differential,
        QuarticCompanionAffine.originCompanionJet_derivative]

/-- The same original derivative inside the complete joint origin ring. -/
def jointActualJet (n : ℕ) : Ring := quarticInclusion (actualJet n)

theorem jointActualJet_value (n : ℕ) :
    (jointActualJet n : Ambient) = copy (QuarticCompanionAffine.originCompanionJet n) := rfl

theorem jointActualJet_derivative (n : ℕ) :
    (jointActualJet n)′ = jointActualJet (n+1) := by
  rw [jointActualJet, ← quarticInclusion_differential, actualJet_derivative]
  rfl

end Origin

open QuarticCompanionFifthRelative
attribute [local instance] QuarticFifthJoint.Origin.algebra
attribute [local instance] QuarticFifthJoint.Origin.differential
attribute [local instance] QuarticFifthJoint.Origin.differentialAlgebra
attribute [local instance] Origin.quarticDifferential
attribute [local instance] QuarticCompanionFifthJoint.Origin.ringDifferential
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] FifthLocal.ConifoldModule.baseAlgebra FifthLocal.ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower
attribute [local instance] QuarticCompanionFifthRelative.ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower

local instance : Differential FifthLocal.ConifoldField.Field :=
  ⟨FifthLocal.ConifoldField.originalDerivative⟩

/-- A certified comparison of the full joint systems; no individual
column is required to be fixed by this choice. -/
def jointComparison : Origin.Ring ≃ₐ[K] QuarticCompanionFifthJoint.Conifold.Ring :=
  Classical.choose QuarticCompanionFifthJoint.origin_conifold_differential_equivalence

theorem jointComparison_differential (a : Origin.Ring) :
    jointComparison a′ = (jointComparison a)′ :=
  Classical.choose_spec QuarticCompanionFifthJoint.origin_conifold_differential_equivalence a

/-- The actual joint origin ring maps faithfully into the conifold fraction field. -/
def jointMap : Origin.Ring →ₐ[K] Extension :=
  (DifferentialFraction.inclusion (K := K)
    (R := QuarticCompanionFifthJoint.Conifold.Ring)).comp jointComparison.toAlgHom

theorem jointMap_injective : Function.Injective jointMap :=
  (IsFractionRing.injective QuarticCompanionFifthJoint.Conifold.Ring Extension).comp
    jointComparison.injective

theorem jointMap_differential (a : Origin.Ring) : jointMap a′ = (jointMap a)′ := by
  change algebraMap QuarticCompanionFifthJoint.Conifold.Ring Extension (jointComparison a′) =
    (algebraMap QuarticCompanionFifthJoint.Conifold.Ring Extension (jointComparison a))′
  rw [DifferentialFraction.derivative_algebraMap, jointComparison_differential]

/-- Restrict the joint comparison to the complete actual quartic factor. -/
def factorMap : Origin.QuarticRing →ₐ[K] Extension :=
  jointMap.comp Origin.quarticInclusion

set_option maxHeartbeats 800000 in
theorem factorMap_injective : Function.Injective factorMap := by
  intro a b h
  exact Origin.quarticInclusion_injective (jointMap_injective h)

theorem factorMap_differential (a : Origin.QuarticRing) :
    factorMap a′ = (factorMap a)′ := by
  change jointMap (Origin.quarticInclusion a′) = (jointMap (Origin.quarticInclusion a))′
  rw [Origin.quarticInclusion_differential, jointMap_differential]

/-- The comparison maps the full augmented origin factor onto the exact
quartic algebra used by the relative independence theorem. -/
theorem factorMap_range : factorMap.range = quarticAlgebra := by
  exact solutionRing_range_eq_of_same_system constants
    QuarticCompanionAffine.augmentedMatrix
    (ringMatrix (K := K) QuarticCompanionFifthJoint.Origin.quarticUnit) quarticUnit
    (ringMatrix_equation QuarticCompanionAffine.augmentedMatrix
      QuarticCompanionFifthJoint.Origin.quarticUnit
      QuarticCompanionFifthJoint.Origin.quartic_equation)
    quarticUnit_equation
    (ringMatrix_generates QuarticCompanionFifthJoint.Origin.quarticUnit)
    factorMap factorMap_differential

theorem factorMap_mem_quarticField (a : Origin.QuarticRing) : factorMap a ∈ quarticField := by
  apply IntermediateField.algebra_adjoin_le_adjoin K _
  change factorMap a ∈ quarticAlgebra
  rw [← factorMap_range]
  exact factorMap.mem_range_self a

local instance : Algebra Origin.QuarticRing (FractionRing Origin.QuarticRing) :=
  OreLocalization.instAlgebra
local instance : Algebra K (FractionRing Origin.QuarticRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := Origin.QuarticRing)

/-- The induced faithful comparison of the complete augmented quartic fields. -/
def factorFractionMap : FractionRing Origin.QuarticRing →ₐ[K] Extension :=
  DifferentialFraction.embedding factorMap factorMap_injective

theorem factorFractionMap_algebraMap (a : Origin.QuarticRing) :
    factorFractionMap (algebraMap Origin.QuarticRing (FractionRing Origin.QuarticRing) a) =
      factorMap a := DifferentialFraction.embedding_algebraMap factorMap factorMap_injective a

theorem factorFractionMap_differential (a : FractionRing Origin.QuarticRing) :
    factorFractionMap a′ = (factorFractionMap a)′ :=
  DifferentialFraction.embedding_differential factorMap factorMap_injective
    factorMap_differential a

/-- The full field image, not just the displayed companion column, is
the complete augmented quartic field in the joint conifold model. -/
theorem factorFractionMap_fieldRange : factorFractionMap.fieldRange = quarticField := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    change factorFractionMap a ∈ quarticField
    obtain ⟨u,v,_,rfl⟩ := IsFractionRing.div_surjective Origin.QuarticRing a
    rw [map_div₀, factorFractionMap_algebraMap, factorFractionMap_algebraMap]
    exact quarticField.div_mem (factorMap_mem_quarticField u) (factorMap_mem_quarticField v)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    have hi : coordinates quarticUnit i ∈ factorMap.range := by
      rw [factorMap_range]
      exact coordinate_mem_solutionRing quarticUnit i
    obtain ⟨a,ha⟩ := hi
    exact ⟨algebraMap Origin.QuarticRing (FractionRing Origin.QuarticRing) a,
      (factorFractionMap_algebraMap a).trans ha⟩

/-- The image of the original canonical companion derivative under the
actual joint differential comparison. -/
def transportedCompanionJet (n : ℕ) : Extension := jointMap (Origin.jointActualJet n)

theorem transportedCompanionJet_eq_factorMap (n : ℕ) :
    transportedCompanionJet n = factorMap (Origin.actualJet n) := rfl

theorem transportedCompanionJet_mem_quarticAlgebra (n : ℕ) :
    transportedCompanionJet n ∈ quarticAlgebra := by
  rw [transportedCompanionJet_eq_factorMap, ← factorMap_range]
  exact factorMap.mem_range_self (Origin.actualJet n)

/-- Every original actual quartic companion derivative lies in the
precise base of the fifth relative transcendence-basis theorem. -/
theorem transportedCompanionJet_mem_quarticField (n : ℕ) :
    transportedCompanionJet n ∈ quarticField :=
  factorMap_mem_quarticField (Origin.actualJet n)

theorem transportedCompanionJet_derivative (n : ℕ) :
    (transportedCompanionJet n)′ = transportedCompanionJet (n+1) := by
  rw [transportedCompanionJet, ← jointMap_differential, Origin.jointActualJet_derivative]
  rfl

end
end BinomialPowerSums.QuarticCompanionFifthTransport
