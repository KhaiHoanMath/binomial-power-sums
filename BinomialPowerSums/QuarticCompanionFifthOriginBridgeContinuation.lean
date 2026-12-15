import BinomialPowerSums.QuarticCompanionFifthTransportContinuation
import BinomialPowerSums.QuarticCompanionFifthRelativeDerivativeField

/-!
# The original fifth seed in the same comparison as the quartic companion

The published fifth origin solution ring includes into the right block of
the actual augmented joint origin system. Composing this inclusion with
the same differential comparison used for the quartic companion gives a
specific embedding of the full fifth solution field.

Every fifth seed derivative is identified with an explicit element of the
joint origin ring whose ambient value is the original formal series. The
relative independence theorem therefore applies to the actual two origin
families through one comparison, without preserving a selected conifold
column by assumption.
-/

namespace BinomialPowerSums.QuarticCompanionFifthOriginBridge

open RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionRingComparison.originDifferential
set_option backward.isDefEq.respectTransparency false

namespace Origin

open QuarticFifthJoint.Origin QuarticCompanionFifthRelative
attribute [local instance] QuarticFifthJoint.Origin.algebra
attribute [local instance] QuarticFifthJoint.Origin.constantAlgebra
attribute [local instance] QuarticFifthJoint.Origin.differential
attribute [local instance] QuarticFifthJoint.Origin.differentialAlgebra
attribute [local instance] QuarticFifthJoint.Origin.constantTower
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Origin.ringDifferential

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

abbrev Ring := QuarticCompanionFifthTransport.Origin.Ring
abbrev FifthRing := FifthSolutionRingComparison.OriginRing

theorem fifthRing_mem (a : FifthRing) :
    QuarticFifthJoint.Origin.fifthInclusion a ∈ Ring := by
  have hm : QuarticFifthJoint.Origin.fifthInclusion (a : FifthSolutionField.Extension) ∈
      FifthRing.map QuarticFifthJoint.Origin.fifthInclusion :=
    Subalgebra.mem_map.mpr ⟨a,a.property,rfl⟩
  rw [image_solutionRing] at hm
  exact solutionRing_directSum_right QuarticCompanionFifthJoint.Origin.quarticUnit
    QuarticFifthJoint.Origin.fifthUnit hm

/-- The published actual fifth origin ring sits in the right joint block. -/
def fifthRingMap : FifthRing →ₐ[K] Ring :=
  (QuarticFifthJoint.Origin.fifthInclusion.comp FifthRing.val).codRestrict Ring fifthRing_mem

theorem fifthRingMap_injective : Function.Injective fifthRingMap := by
  intro a b h
  apply Subtype.ext
  apply QuarticFifthJoint.Origin.fifthInclusion.injective
  exact congrArg (fun x : Ring => (x : Ambient)) h

theorem fifthRingMap_differential (a : FifthRing) :
    fifthRingMap a′ = (fifthRingMap a)′ := by
  apply Subtype.ext
  have hs := solutionRing_derivative_coe FifthSolutionField.systemMatrix
    FifthSolutionRingComparison.originUnit FifthSolutionRingComparison.origin_equation a
  have ht := solutionRing_derivative_coe QuarticCompanionFifthJoint.systemMatrix
    QuarticCompanionFifthJoint.Origin.fundamentalUnit
    QuarticCompanionFifthJoint.Origin.equation (fifthRingMap a)
  exact (congrArg QuarticFifthJoint.Origin.fifthInclusion hs).trans
    ((QuarticFifthJoint.Origin.fifthInclusion_differential
      (a : FifthSolutionField.Extension)).symm.trans ht.symm)

/-- All derivatives of the actual fifth seed already lie in its
fundamental solution ring, before passing to fractions. -/
theorem allSeedJet_mem (n : ℕ) : allSeedJet n ∈ FifthRing := by
  induction n with
  | zero =>
    rw [show allSeedJet 0 = seedJet 0 from allSeedJet_initial 0]
    change (1/6 : FifthSolutionField.Extension) *
      FifthSolutionField.fundamentalMatrix 0 3 ∈ FifthRing
    apply FifthRing.mul_mem
    · have h := FifthRing.algebraMap_mem (1/6 : K)
      simpa only [map_div₀,map_one,map_ofNat] using h
    · exact coordinate_mem_solutionRing FifthSolutionRingComparison.originUnit (.inl (0,3))
  | succ n ih =>
    rw [← allSeedJet_succ]
    exact derivative_mem_solutionRing FifthSolutionField.systemMatrix
      FifthSolutionRingComparison.originUnit FifthSolutionRingComparison.origin_equation
      (allSeedJet n) ih

def seedRingJet (n : ℕ) : FifthRing := ⟨allSeedJet n,allSeedJet_mem n⟩

theorem seedRingJet_derivative (n : ℕ) : (seedRingJet n)′ = seedRingJet (n+1) := by
  apply Subtype.ext
  exact (solutionRing_derivative_coe FifthSolutionField.systemMatrix
    FifthSolutionRingComparison.originUnit FifthSolutionRingComparison.origin_equation
    (seedRingJet n)).trans (allSeedJet_succ n)

/-- A concrete original fifth derivative inside the actual joint origin ring. -/
def sourceSeedJet (n : ℕ) : Ring := fifthRingMap (seedRingJet n)

theorem sourceSeedJet_value (n : ℕ) :
    (sourceSeedJet n : Ambient) =
      copy (QuarticJet.Frobenius.coefficient (complexJet n)) := by
  change copy (allSeedJet n : E) = _
  rw [allSeedJet_origin_value]

theorem sourceSeedJet_derivative (n : ℕ) :
    (sourceSeedJet n)′ = sourceSeedJet (n+1) := by
  rw [sourceSeedJet, ← fifthRingMap_differential, seedRingJet_derivative]
  rfl

end Origin

open QuarticCompanionFifthRelative
attribute [local instance] QuarticFifthJoint.Origin.algebra
attribute [local instance] QuarticFifthJoint.Origin.differential
attribute [local instance] QuarticFifthJoint.Origin.differentialAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Origin.ringDifferential
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower
attribute [local instance] QuarticCompanionFifthRelative.ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower

local instance : Algebra Origin.FifthRing (FractionRing Origin.FifthRing) :=
  OreLocalization.instAlgebra
local instance : Algebra K (FractionRing Origin.FifthRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := Origin.FifthRing)
local instance : Algebra quarticField Extension := quarticField.toAlgebra

/-- Use the same joint comparison as the actual quartic companion. -/
def fifthToJoint : Origin.FifthRing →ₐ[K] Extension :=
  QuarticCompanionFifthTransport.jointMap.comp Origin.fifthRingMap

theorem fifthToJoint_injective : Function.Injective fifthToJoint :=
  QuarticCompanionFifthTransport.jointMap_injective.comp Origin.fifthRingMap_injective

theorem fifthToJoint_differential (a : Origin.FifthRing) :
    fifthToJoint a′ = (fifthToJoint a)′ := by
  change QuarticCompanionFifthTransport.jointMap (Origin.fifthRingMap a′) =
    (QuarticCompanionFifthTransport.jointMap (Origin.fifthRingMap a))′
  rw [Origin.fifthRingMap_differential, QuarticCompanionFifthTransport.jointMap_differential]

def fifthFractionMap : FractionRing Origin.FifthRing →ₐ[K] Extension :=
  DifferentialFraction.embedding fifthToJoint fifthToJoint_injective

theorem fifthFractionMap_differential (a : FractionRing Origin.FifthRing) :
    fifthFractionMap a′ = (fifthFractionMap a)′ :=
  DifferentialFraction.embedding_differential fifthToJoint fifthToJoint_injective
    fifthToJoint_differential a

/-- The fifth field embedding induced by the actual augmented joint
origin comparison, rather than by a separately chosen local comparison. -/
def actualFifthEmbedding : FifthSolutionField.Extension →ₐ[K] Extension :=
  fifthFractionMap.comp FifthSolutionRingComparison.originFractionEquiv.symm.toAlgHom

theorem actualFifthEmbedding_differential (a : FifthSolutionField.Extension) :
    actualFifthEmbedding a′ = (actualFifthEmbedding a)′ := by
  have hs : FifthSolutionRingComparison.originFractionEquiv.symm a′ =
      (FifthSolutionRingComparison.originFractionEquiv.symm a)′ := by
    apply FifthSolutionRingComparison.originFractionEquiv.injective
    simpa only [AlgEquiv.apply_symm_apply] using
      (FifthSolutionRingComparison.originFractionEquiv_differential
        (FifthSolutionRingComparison.originFractionEquiv.symm a)).symm
  change fifthFractionMap (FifthSolutionRingComparison.originFractionEquiv.symm a′) =
    (fifthFractionMap (FifthSolutionRingComparison.originFractionEquiv.symm a))′
  rw [hs,fifthFractionMap_differential]

theorem actualFifthEmbedding_ring (a : Origin.FifthRing) :
    actualFifthEmbedding (a : FifthSolutionField.Extension) =
      QuarticCompanionFifthTransport.jointMap (Origin.fifthRingMap a) := by
  have hs : FifthSolutionRingComparison.originFractionEquiv.symm
      (a : FifthSolutionField.Extension) =
      algebraMap Origin.FifthRing (FractionRing Origin.FifthRing) a := by
    apply FifthSolutionRingComparison.originFractionEquiv.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (FifthSolutionRingComparison.originFractionMap_algebraMap a).symm
  change fifthFractionMap (FifthSolutionRingComparison.originFractionEquiv.symm
    (a : FifthSolutionField.Extension)) = _
  rw [hs]
  exact DifferentialFraction.embedding_algebraMap fifthToJoint fifthToJoint_injective a

/-- The image of an actual original fifth seed derivative under the
same comparison that transports the canonical quartic companion. -/
def transportedSeedJet (n : ℕ) : Extension :=
  QuarticCompanionFifthTransport.jointMap (Origin.sourceSeedJet n)

theorem actualFifthEmbedding_allSeedJet (n : ℕ) :
    actualFifthEmbedding (allSeedJet n) = transportedSeedJet n :=
  actualFifthEmbedding_ring (Origin.seedRingJet n)

theorem transportedSeedJet_derivative (n : ℕ) :
    (transportedSeedJet n)′ = transportedSeedJet (n+1) := by
  rw [transportedSeedJet, ← QuarticCompanionFifthTransport.jointMap_differential,
    Origin.sourceSeedJet_derivative]
  rfl

/-- Four original fifth seed jets are independent over the complete
augmented quartic factor transported through that very same comparison. -/
theorem four_actual_fifth_jets_independent :
    AlgebraicIndependent quarticField (fun i : Fin 4 => transportedSeedJet i.val) := by
  have h := four_seed_jets_of_embedding actualFifthEmbedding actualFifthEmbedding_differential
  simpa only [← allSeedJet_initial, actualFifthEmbedding_allSeedJet] using h

local instance : Algebra QuarticCompanionFifthTransport.Origin.QuarticRing Origin.Ring :=
  QuarticCompanionFifthTransport.Origin.quarticInclusion.toRingHom.toAlgebra

/-- The same quartic coefficients, viewed in the relative base field. -/
def originCoefficientMap : QuarticCompanionFifthTransport.Origin.QuarticRing →+* quarticField :=
  (QuarticCompanionFifthTransport.factorMap.codRestrict quarticField.toSubalgebra
    QuarticCompanionFifthTransport.factorMap_mem_quarticField).toRingHom

theorem originCoefficientMap_injective : Function.Injective originCoefficientMap := by
  intro a b h
  apply QuarticCompanionFifthTransport.factorMap_injective
  exact congrArg (fun x : quarticField => (x : Extension)) h

/-- Independence is also stated directly in the original joint ring,
with coefficients in the complete original augmented quartic solution
ring. All four displayed elements have their actual series values by
`Origin.sourceSeedJet_value`. -/
theorem four_source_fifth_jets_independent :
    AlgebraicIndependent QuarticCompanionFifthTransport.Origin.QuarticRing
      (fun i : Fin 4 => Origin.sourceSeedJet i.val) := by
  apply four_actual_fifth_jets_independent.of_ringHom_of_comp_eq
    originCoefficientMap QuarticCompanionFifthTransport.jointMap.toRingHom
    originCoefficientMap_injective
  ext a
  rfl

end
end BinomialPowerSums.QuarticCompanionFifthOriginBridge
