import BinomialPowerSums.QuarticCompanionFifthOriginBridgeContinuation

/-!
# The complete derivative field for the actual common-origin comparison

Both the original quartic companion and the original fifth seed are
transported through one joint differential comparison. The fifth seed's
complete derivative field over the complete augmented quartic factor is
rational of relative degree four. Every four consecutive derivatives
give a transcendence basis and generate the entire field.
-/

namespace BinomialPowerSums.QuarticCompanionFifthOriginBridge

open RelativePeriodAlgebra FifthComplex DifferentialMatrix QuarticCompanionFifthRelative
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower
attribute [local instance] QuarticCompanionFifthRelative.ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 30000

local instance : CommRing Ring := inferInstance
local instance : DistribMulAction Ring Ring :=
  (Semiring.toModule : _root_.Module Ring Ring).toDistribMulAction
local instance : Field Extension := inferInstance
local instance : Field quarticField := inferInstance
local instance : Algebra K quarticField := quarticField.toSubalgebra.algebra
local instance : Algebra quarticField Extension := quarticField.toAlgebra
local instance : IsScalarTower K quarticField Extension :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem transportedSeedJet_linear_combination (k n : ℕ) :
    ∃ a : Fin 4 → K, ∑ i, a i • transportedSeedJet (k+i.val) = transportedSeedJet n := by
  obtain ⟨a,ha⟩ := allSeedJet_linear_combination k n
  refine ⟨a,?_⟩
  simpa only [map_sum,map_smul,actualFifthEmbedding_allSeedJet] using
    congrArg actualFifthEmbedding ha

/-- The complete fifth seed derivative field over the actual augmented
quartic factor, using the same original comparison for both families. -/
def actualDerivativeField : IntermediateField quarticField Extension :=
  IntermediateField.adjoin quarticField (Set.range transportedSeedJet)

def actualSeedJetField : IntermediateField quarticField Extension :=
  IntermediateField.adjoin quarticField
    (Set.range (fun i : Fin 4 => transportedSeedJet i.val))

theorem actualSeedJetField_trdeg : Algebra.trdeg quarticField actualSeedJetField = 4 := by
  simpa only [actualSeedJetField,Fintype.card_fin,Nat.cast_ofNat] using
    QuarticRepresentativeDerivativeFields.independent_adjoin_trdeg
      (fun i : Fin 4 => transportedSeedJet i.val) four_actual_fifth_jets_independent

theorem actual_shifted_jets_generate (k : ℕ) :
    IntermediateField.adjoin quarticField
      (Set.range (fun i : Fin 4 => transportedSeedJet (k+i.val))) =
      actualDerivativeField := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin quarticField _ ⟨k+i.val,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨n,rfl⟩
    obtain ⟨a,ha⟩ := transportedSeedJet_linear_combination k n
    rw [← ha]
    apply IntermediateField.sum_mem
    intro i _
    rw [Algebra.smul_def]
    apply IntermediateField.mul_mem
    · rw [IsScalarTower.algebraMap_apply K quarticField Extension]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin quarticField _ ⟨i,rfl⟩

theorem actualDerivativeField_eq_actualSeedJetField :
    actualDerivativeField = actualSeedJetField := by
  rw [← actual_shifted_jets_generate 0]
  simp only [Nat.zero_add,actualSeedJetField]

/-- The actual original fifth seed contributes exact relative derivative
transcendence degree four over the transported augmented quartic factor. -/
theorem actualDerivativeField_trdeg :
    Algebra.trdeg quarticField actualDerivativeField = 4 := by
  rw [actualDerivativeField_eq_actualSeedJetField]
  exact actualSeedJetField_trdeg

local instance : Algebra quarticField actualDerivativeField :=
  actualDerivativeField.toSubalgebra.algebra

local instance : FaithfulSMul quarticField actualDerivativeField :=
  (faithfulSMul_iff_algebraMap_injective quarticField actualDerivativeField).mpr
    (algebraMap quarticField actualDerivativeField).injective

def shiftedActualSeedJets (k : ℕ) (i : Fin 4) : actualDerivativeField :=
  ⟨transportedSeedJet (k+i.val),
    IntermediateField.subset_adjoin quarticField _ ⟨k+i.val,rfl⟩⟩

theorem shiftedActualSeedJets_generate (k : ℕ) :
    IntermediateField.adjoin quarticField (Set.range (shiftedActualSeedJets k)) = ⊤ := by
  apply IntermediateField.lift_injective actualDerivativeField
  rw [IntermediateField.lift_adjoin,← Set.range_comp,IntermediateField.lift_top]
  exact actual_shifted_jets_generate k

private theorem shiftedActualSeedJets_algebraic (k : ℕ) :
    Algebra.IsAlgebraic (Algebra.adjoin quarticField (Set.range (shiftedActualSeedJets k)))
      actualDerivativeField := by
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin quarticField (Set.range (shiftedActualSeedJets k)) := by
    rw [shiftedActualSeedJets_generate]
    exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (A := actualDerivativeField)
    (⟨x,hx⟩ : IntermediateField.adjoin quarticField (Set.range (shiftedActualSeedJets k)))

theorem shiftedActualSeedJets_transcendenceBasis (k : ℕ) :
    IsTranscendenceBasis quarticField (shiftedActualSeedJets k) := by
  let := shiftedActualSeedJets_algebraic k
  apply Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite quarticField
    (shiftedActualSeedJets k)
  simp [actualDerivativeField_trdeg]

theorem actual_shifted_jets_independent (k : ℕ) :
    AlgebraicIndependent quarticField
      (fun i : Fin 4 => transportedSeedJet (k+i.val)) :=
  (shiftedActualSeedJets_transcendenceBasis k).1.map'
    (f := actualDerivativeField.val) actualDerivativeField.val.injective

local instance : Algebra quarticField (FractionRing (MvPolynomial (Fin 4) quarticField)) :=
  OreLocalization.instAlgebra (R₀ := quarticField) (R := MvPolynomial (Fin 4) quarticField)

/-- Every shifted quartet gives exact rational coordinates for the whole
relative derivative field of the original fifth seed. -/
def actualDerivativeFieldRationalEquiv (k : ℕ) :
    FractionRing (MvPolynomial (Fin 4) quarticField) ≃ₐ[quarticField] actualDerivativeField :=
  (actual_shifted_jets_independent k).aevalEquivField.trans
    (IntermediateField.equivOfEq (actual_shifted_jets_generate k))

theorem actualDerivativeField_derivative (x : Extension) (hx : x ∈ actualDerivativeField) :
    x′ ∈ actualDerivativeField := by
  refine CompanionJets.deriv_adjoin_mem Differential.deriv
    (fun a : quarticField => ⟨⟨(a : Extension)′,quarticField_derivative a a.property⟩,rfl⟩)
    (le_refl actualDerivativeField) ?_ hx
  rintro _ ⟨n,rfl⟩
  rw [transportedSeedJet_derivative]
  exact IntermediateField.subset_adjoin quarticField _ ⟨n+1,rfl⟩

end
end BinomialPowerSums.QuarticCompanionFifthOriginBridge
