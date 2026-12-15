import BinomialPowerSums.QuarticCompanionFifthRelativeJets
import BinomialPowerSums.FifthDerivativeTranscendenceBasis

/-!
# Complete fifth derivative fields over the quartic solution field

The relative independence theorem extends from the initial four jets to
the full field of all derivatives. Every four consecutive derivatives
generate that field and give a transcendence basis and a rational-field
presentation over the complete augmented quartic solution field.
-/

namespace BinomialPowerSums.QuarticCompanionFifthRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] QuarticCompanionFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 30000

local instance : CommRing Ring := inferInstance
local instance : DistribMulAction Ring Ring :=
  (Semiring.toModule : _root_.Module Ring Ring).toDistribMulAction
local instance : Field Extension := inferInstance
local instance : Field quarticField := inferInstance
local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : Algebra K quarticField := quarticField.toSubalgebra.algebra
local instance : Algebra quarticField Extension := quarticField.toAlgebra
local instance : IsScalarTower K quarticField Extension :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def seedVector (n : ℕ) : FifthComplex.Module :=
  (connection.deriv^[n]) (Pi.single 0 1)

theorem seedVector_value (n : ℕ) : seedMap (seedVector n) = complexJet n := by
  induction n with
  | zero => exact seedMap_single 0
  | succ n ih =>
    rw [seedVector,Function.iterate_succ_apply',← seedMap_horizontal]
    change CompanionJets.laurentD (seedMap (seedVector n)) = complexJet (n+1)
    rw [ih,complexJet_succ]

def seedFunctional : FifthComplex.Module →ₗ[K] FifthSolutionField.Extension where
  toFun v := (1/6 : FifthSolutionField.Extension) * FifthSolutionField.basisFunctional 3 v
  map_add' v w := by rw [map_add,mul_add]
  map_smul' a v := by
    rw [(FifthSolutionField.basisFunctional 3).map_smul]
    simp only [RingHom.id_apply,Algebra.smul_def]
    ring

theorem seedFunctional_origin_value (v : FifthComplex.Module) :
    (seedFunctional v : E) = QuarticJet.Frobenius.coefficient (seedMap v) := by
  change (1/6 : E) * topFunctional v = _
  rw [topFunctional_value]
  norm_num [← mul_assoc]

/-- Every ordinary derivative of the actual fifth seed, inside its
published differential solution field. -/
def allSeedJet (n : ℕ) : FifthSolutionField.Extension := seedFunctional (seedVector n)

theorem allSeedJet_origin_value (n : ℕ) :
    (allSeedJet n : E) = QuarticJet.Frobenius.coefficient (complexJet n) := by
  rw [allSeedJet,seedFunctional_origin_value,seedVector_value]

theorem allSeedJet_succ (n : ℕ) : (allSeedJet n)′ = allSeedJet (n+1) := by
  apply Subtype.ext
  change QuarticJet.Frobenius.logDerivative (allSeedJet n : E) = (allSeedJet (n+1) : E)
  rw [allSeedJet_origin_value,allSeedJet_origin_value]
  exact (FormalLog.derivative_coefficient L QuarticJet.x⁻¹ (complexJet n)).trans
    (congrArg QuarticJet.Frobenius.coefficient (complexJet_succ n))

theorem allSeedJet_initial (i : Fin 4) : allSeedJet i.val = seedJet i := by
  apply Subtype.ext
  rw [allSeedJet_origin_value,seedJet_origin_value]

theorem embedded_allSeedJet_succ (n : ℕ) :
    (fifthEmbedding (allSeedJet n))′ = fifthEmbedding (allSeedJet (n+1)) := by
  rw [← fifthEmbedding_differential,allSeedJet_succ]

theorem seedVector_shifted_span (k : ℕ) :
    Submodule.span K (Set.range (fun i : Fin 4 => seedVector (k+i.val))) = ⊤ := by
  have hi : LinearIndependent K (fun i : Fin 4 => seedVector (k+i.val)) := by
    apply LinearIndependent.of_comp seedMap
    simpa only [Function.comp_def,seedVector_value] using shifted_derivatives_independent k
  apply hi.span_eq_top_of_card_eq_finrank
  rw [Fintype.card_fin,FifthComplex.rank_four]

theorem allSeedJet_linear_combination (k n : ℕ) :
    ∃ a : Fin 4 → K, ∑ i, a i • allSeedJet (k+i.val) = allSeedJet n := by
  have hm : seedVector n ∈
      Submodule.span K (Set.range (fun i : Fin 4 => seedVector (k+i.val))) := by
    rw [seedVector_shifted_span]
    trivial
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  refine ⟨a,?_⟩
  simpa only [map_sum,map_smul,allSeedJet] using congrArg seedFunctional ha

/-- The field of all fifth seed derivatives over the entire quartic
augmented solution field, in the actual joint differential field. -/
def allDerivativeField : IntermediateField quarticField Extension :=
  IntermediateField.adjoin quarticField (Set.range (fun n : ℕ => fifthEmbedding (allSeedJet n)))

theorem shifted_seed_jets_generate (k : ℕ) :
    IntermediateField.adjoin quarticField
      (Set.range (fun i : Fin 4 => fifthEmbedding (allSeedJet (k+i.val)))) =
      allDerivativeField := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact IntermediateField.subset_adjoin quarticField _ ⟨k+i.val,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨n,rfl⟩
    obtain ⟨a,ha⟩ := allSeedJet_linear_combination k n
    change fifthEmbedding (allSeedJet n) ∈ _
    rw [← ha,map_sum]
    apply IntermediateField.sum_mem
    intro i _
    rw [Algebra.smul_def,map_mul,fifthEmbedding.commutes]
    apply IntermediateField.mul_mem
    · rw [← IsScalarTower.algebraMap_apply K quarticField Extension]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin quarticField _ ⟨i,rfl⟩

theorem allDerivativeField_eq_seedJetField : allDerivativeField = seedJetField := by
  rw [← shifted_seed_jets_generate 0]
  simp only [Nat.zero_add,allSeedJet_initial,seedJetField]

/-- The exact relative transcendence degree of the complete fifth seed
derivative field is four. -/
theorem allDerivativeField_trdeg : Algebra.trdeg quarticField allDerivativeField = 4 := by
  rw [allDerivativeField_eq_seedJetField]
  exact seedJetField_trdeg

local instance : Algebra quarticField allDerivativeField :=
  allDerivativeField.toSubalgebra.algebra

local instance : FaithfulSMul quarticField allDerivativeField :=
  (faithfulSMul_iff_algebraMap_injective quarticField allDerivativeField).mpr
    (algebraMap quarticField allDerivativeField).injective

def shiftedSeedJets (k : ℕ) (i : Fin 4) : allDerivativeField :=
  ⟨fifthEmbedding (allSeedJet (k+i.val)),
    IntermediateField.subset_adjoin quarticField _ ⟨k+i.val,rfl⟩⟩

theorem shiftedSeedJets_generate (k : ℕ) :
    IntermediateField.adjoin quarticField (Set.range (shiftedSeedJets k)) = ⊤ := by
  apply IntermediateField.lift_injective allDerivativeField
  rw [IntermediateField.lift_adjoin,← Set.range_comp,IntermediateField.lift_top]
  exact shifted_seed_jets_generate k

private theorem shiftedSeedJets_algebraic (k : ℕ) :
    Algebra.IsAlgebraic (Algebra.adjoin quarticField (Set.range (shiftedSeedJets k)))
      allDerivativeField := by
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin quarticField (Set.range (shiftedSeedJets k)) := by
    rw [shiftedSeedJets_generate]
    exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (A := allDerivativeField)
    (⟨x,hx⟩ : IntermediateField.adjoin quarticField (Set.range (shiftedSeedJets k)))

/-- Every four consecutive fifth derivatives are a transcendence basis
over the whole augmented quartic field. -/
theorem shiftedSeedJets_transcendenceBasis (k : ℕ) :
    IsTranscendenceBasis quarticField (shiftedSeedJets k) := by
  let := shiftedSeedJets_algebraic k
  apply Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite quarticField
    (shiftedSeedJets k)
  simp [allDerivativeField_trdeg]

theorem shifted_seed_jets_independent (k : ℕ) :
    AlgebraicIndependent quarticField
      (fun i : Fin 4 => fifthEmbedding (allSeedJet (k+i.val))) := by
  exact (shiftedSeedJets_transcendenceBasis k).1.map'
    (f := allDerivativeField.val) allDerivativeField.val.injective

local instance : Algebra quarticField (FractionRing (MvPolynomial (Fin 4) quarticField)) :=
  OreLocalization.instAlgebra (R₀ := quarticField) (R := MvPolynomial (Fin 4) quarticField)

/-- Any shifted quartet gives an exact rational-function presentation of
the complete relative derivative field. -/
def allDerivativeFieldRationalEquiv (k : ℕ) :
    FractionRing (MvPolynomial (Fin 4) quarticField) ≃ₐ[quarticField] allDerivativeField :=
  (shifted_seed_jets_independent k).aevalEquivField.trans
    (IntermediateField.equivOfEq (shifted_seed_jets_generate k))

/-- The complete quartic solution field is closed under the actual
derivation of the joint field. -/
theorem quarticField_derivative (x : Extension) (hx : x ∈ quarticField) :
    x′ ∈ quarticField := by
  refine CompanionJets.deriv_adjoin_mem Differential.deriv
    (fun a : K => ⟨a′,deriv_algebraMap a⟩) (le_refl quarticField) ?_ hx
  rintro _ ⟨i,rfl⟩
  apply IntermediateField.algebra_adjoin_le_adjoin K _
  exact derivative_mem_solutionRing QuarticCompanionAffine.augmentedMatrix quarticUnit
    quarticUnit_equation _ (coordinate_mem_solutionRing quarticUnit i)

/-- Adjoining every fifth derivative gives a differential field over the
already differential complete quartic factor. -/
theorem allDerivativeField_derivative (x : Extension) (hx : x ∈ allDerivativeField) :
    x′ ∈ allDerivativeField := by
  refine CompanionJets.deriv_adjoin_mem Differential.deriv
    (fun a : quarticField => ⟨⟨(a : Extension)′,quarticField_derivative a a.property⟩,rfl⟩)
    (le_refl allDerivativeField) ?_ hx
  rintro _ ⟨n,rfl⟩
  rw [embedded_allSeedJet_succ]
  exact IntermediateField.subset_adjoin quarticField _ ⟨n+1,rfl⟩

end
end BinomialPowerSums.QuarticCompanionFifthRelative
