import BinomialPowerSums.QuarticFifthRelativeAugmentedJets
import BinomialPowerSums.QuarticFifthRelativeCompanionSource
import BinomialPowerSums.FifthCompanionShiftedJets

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
local instance augmentedDerivativeExtensionField : Field Extension := inferInstance
local instance augmentedDerivativeQuarticField : Field quarticField := inferInstance
local instance augmentedDerivativeBaseAlgebra : Algebra K quarticField :=
  quarticField.toSubalgebra.algebra
local instance augmentedDerivativeAmbientAlgebra : Algebra quarticField Extension :=
  quarticField.toAlgebra
local instance augmentedDerivativeBaseTower : IsScalarTower K quarticField Extension :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
local instance augmentedDerivativeSourceAlgebra : Algebra K Source :=
  (Source).toSubalgebra.algebra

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

private theorem fifthDerivativeEmbedding_mem_fifthJetField (x : Source) :
    fifthDerivativeEmbedding x ∈ fifthJetField := by
  have hx : x ∈ IntermediateField.adjoin K (Set.range FifthCompanionJets.candidateTuple) := by
    rw [FifthCompanionJets.candidateTuple_generates]
    trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    rw [fifthDerivativeEmbedding_candidate]
    apply IntermediateField.subset_adjoin
    exact Set.mem_range_self p
  | algebraMap a =>
    rw [fifthDerivativeEmbedding.commutes,IsScalarTower.algebraMap_apply K quarticField Extension]
    exact fifthJetField.algebraMap_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact fifthJetField.add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact fifthJetField.mul_mem hx hy
  | inv x _ hx =>
    rw [map_inv₀]
    exact fifthJetField.inv_mem hx

theorem fifthDerivativeField_eq_fifthJetField :
    fifthDerivativeField = fifthJetField := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    exact fifthDerivativeEmbedding_mem_fifthJetField (sourceDerivativeJet p)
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

local instance augmentedDerivativeFieldAlgebra : Algebra quarticField fifthDerivativeField :=
  fifthDerivativeField.toSubalgebra.algebra
local instance augmentedDerivativeFieldFaithfulSMul : FaithfulSMul quarticField fifthDerivativeField :=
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

local instance augmentedDerivativePolynomialAlgebra :
    Algebra quarticField (MvPolynomial (Fin 3 × Fin 4) quarticField) :=
  AddMonoidAlgebra.algebra

local instance augmentedDerivativeFractionAlgebra : Algebra quarticField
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
local instance augmentedDerivativeLaurentDifferential : Differential L := ⟨laurentD⟩
local instance augmentedDerivativeLogDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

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
