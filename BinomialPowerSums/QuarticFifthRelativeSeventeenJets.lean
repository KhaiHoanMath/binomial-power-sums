import BinomialPowerSums.QuarticFifthRelativeAugmentedJets
import BinomialPowerSums.SeedLogQuarticBasis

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

local instance seventeenJetsQuarticBaseAlgebra : Algebra K quarticField :=
  quarticField.toSubalgebra.algebra
local instance seventeenJetsQuarticExtensionAlgebra : Algebra quarticField Extension :=
  quarticField.toAlgebra
local instance seventeenJetsQuarticScalarTower : IsScalarTower K quarticField Extension :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
local instance seventeenJetsLaurentQuarticAlgebra : Algebra K (jetField QuarticJet.labels) :=
  (jetField QuarticJet.labels).toSubalgebra.algebra
local instance seventeenJetsAmbientCharZero : CharZero E :=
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

local instance seventeenJetsRationalFunctionAlgebra :
    Algebra K (FractionRing (MvPolynomial MixedJetIndex K)) :=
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
