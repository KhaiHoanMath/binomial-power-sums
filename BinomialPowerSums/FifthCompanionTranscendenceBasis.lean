import BinomialPowerSums.FifthCompanionTranslationSpace
import BinomialPowerSums.FifthCompanionJetBounds
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# The complete fifth-power companion derivative basis

The first four derivatives of each of the three canonical companions
are jointly algebraically independent. They rationally generate the
complete companion differential field, whose transcendence degree is
therefore twelve. Every companion contributes exactly four degrees in
any injective ordering. This verifies the prescribed derivative basis
and successive increments of Theorem 12.1 for the ordinary fifth-power
singleton, without asserting the still separate mixed-exponent case.
-/

namespace BinomialPowerSums.FifthCompanionJets

open PeriodSubquotient RelativePeriodAlgebra FifthComplex FifthCompanionField
open CompanionJets PrimeJet Companions
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra FifthComplex.parameter
attribute [local instance] rationalDifferentialAlgebra logarithmAlgebra
attribute [local instance] rationalLogarithmTower laurentLogarithmTower logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.inclusionAlgebra
attribute [local instance] FifthSolutionField.baseInclusionTower FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
attribute [local instance] FifthSolutionField.constantInclusionTower
attribute [local instance] FifthCompanionField.baseAlgebra FifthCompanionField.inclusionAlgebra
attribute [local instance] FifthCompanionField.baseInclusionTower FifthCompanionField.differential
attribute [local instance] FifthCompanionField.differentialAlgebra
attribute [local instance] FifthCompanionField.constantAlgebra FifthCompanionField.constantTower
attribute [local instance] FifthCompanionField.constantInclusionTower
attribute [local instance] homogeneousAlgebra homogeneousTower homogeneousConstantTower
attribute [local instance] homogeneousInclusionTower homogeneousDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 2000

local notation "B" => FifthSolutionField.Extension
local notation "S" => FifthCompanionField.Extension

local instance : Algebra K Field := Field.toSubalgebra.algebra
local instance : _root_.Module K Field := @Algebra.toModule K Field _ _ inferInstance
local instance : _root_.Module K B := @Algebra.toModule K B _ _ FifthSolutionField.baseAlgebra
local instance : _root_.Module K S := @Algebra.toModule K S _ _ FifthCompanionField.baseAlgebra
local instance : _root_.Module B S := @Algebra.toModule B S _ _ homogeneousAlgebra
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
local instance : FaithfulSMul K Field :=
  (faithfulSMul_iff_algebraMap_injective K Field).mpr (algebraMap K Field).injective

/-- The actual seed quartet in the homogeneous field; the chosen
fundamental seed column is normalized by its certified factor six. -/
def seedTuple (i : Fin 4) : B :=
  algebraMap K B (1/6 : K)*FifthSolutionField.fundamentalMatrix i 3

theorem seedTuple_independent : AlgebraicIndependent K seedTuple :=
  FifthSolutionField.scaled_column_independent_of_fullOrbit 3
    (FifthSolutionField.fullColumnOrbit 3) (1/6 : K) (by norm_num)

def combinedTuple : (Fin 2 × Fin 4) ⊕ Fin 4 → S :=
  Sum.elim FifthCompanionTranslations.tuple (algebraMap B S ∘ seedTuple)

theorem combinedTuple_independent : AlgebraicIndependent K combinedTuple :=
  seedTuple_independent.sumElim_comp FifthCompanionTranslations.eight_jets_over_homogeneous

private def splitIndex (p : Fin 3 × Fin 4) : (Fin 2 × Fin 4) ⊕ Fin 4 :=
  Fin.cases (Sum.inr p.2) (fun j => Sum.inl (j,p.2)) p.1

private theorem splitIndex_injective : Function.Injective splitIndex := by
  decide

/-- The three actual initial four-jet blocks in the augmented field. -/
def allTuple (p : Fin 3 × Fin 4) : S := combinedTuple (splitIndex p)

theorem allTuple_independent : AlgebraicIndependent K allTuple :=
  combinedTuple_independent.comp splitIndex splitIndex_injective

theorem allTuple_coe (p : Fin 3 × Fin 4) :
    (allTuple p : E) = QuarticJet.Frobenius.coefficient
      (jet (ordinaryCompanion 5 p.1.val) p.2.val) := by
  rcases p with ⟨j,i⟩
  cases j using Fin.cases with
  | zero =>
    change algebraMap K E (1/6 : K)*
      (FifthSolutionField.fundamentalMatrix i 3 : E) = _
    rw [FifthSolutionField.seed_column_value]
    have hseed : complexJet i.val = jet (ordinaryCompanion 5 0) i.val := by
      simp only [complexJet_eq_seedJet,Label.companion,Label.seedIndex,Nat.reduceAdd]
    rw [hseed]
    norm_num [map_div₀,map_ofNat,← mul_assoc]
  | succ j =>
    change (companionFunctional j (Pi.single i 1) : E) = _
    rw [companionFunctional_coe,FifthCompanionAffine.functional_single]

/-- The twelve specified canonical derivatives are jointly independent
in the original Laurent-series field. -/
theorem twelve_laurent_jets_independent :
    AlgebraicIndependent K (fun p : Fin 3 × Fin 4 =>
      jet (ordinaryCompanion 5 p.1.val) p.2.val) := by
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K L E)
  have h := allTuple_independent.map' (f := FifthCompanionField.field.val) Subtype.val_injective
  convert h using 1
  funext p
  exact (allTuple_coe p).symm

/-- All twelve rational generating jets of the complete companion field
are jointly algebraically independent. -/
theorem candidateTuple_independent : AlgebraicIndependent K candidateTuple := by
  apply AlgebraicIndependent.of_comp Field.val
  exact twelve_laurent_jets_independent

/-- The first four derivatives of every canonical fifth-power companion
form a transcendence basis of the entire companion derivative field. -/
theorem candidateTuple_transcendenceBasis : IsTranscendenceBasis K candidateTuple := by
  apply candidateTuple_independent.isTranscendenceBasis_iff_isAlgebraic.mpr
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin K (Set.range candidateTuple) := by
    rw [candidateTuple_generates]
    trivial
  exact isAlgebraic_algebraMap (A := Field)
    (⟨x,hx⟩ : IntermediateField.adjoin K (Set.range candidateTuple))

/-- Exact transcendence degree of the complete fifth-power companion field. -/
theorem trdeg_twelve : Algebra.trdeg K Field = 12 := by
  simpa using candidateTuple_transcendenceBasis.cardinalMk_eq_trdeg.symm

local instance candidateFractionAlgebra :
    Algebra K (FractionRing (MvPolynomial (Fin 3 × Fin 4) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin 3 × Fin 4) K)

/-- The twelve initial Laurent-series jets generate the actual complete
companion differential field. -/
theorem twelve_laurent_jets_generate :
    IntermediateField.adjoin K (Set.range (fun p : Fin 3 × Fin 4 =>
      jet (ordinaryCompanion 5 p.1.val) p.2.val)) = Field := by
  have h := congrArg IntermediateField.lift candidateTuple_generates
  rw [IntermediateField.lift_adjoin,← Set.range_comp,IntermediateField.lift_top] at h
  exact h

local instance initialJetAdjoinAlgebra : Algebra K
    (IntermediateField.adjoin K (Set.range (fun p : Fin 3 × Fin 4 =>
      jet (ordinaryCompanion 5 p.1.val) p.2.val))) :=
  (IntermediateField.adjoin K (Set.range (fun p : Fin 3 × Fin 4 =>
    jet (ordinaryCompanion 5 p.1.val) p.2.val))).toSubalgebra.algebra

/-- The twelve initial jets are rational coordinates on the complete
fifth-power companion derivative field. -/
def fieldRationalEquiv :
    FractionRing (MvPolynomial (Fin 3 × Fin 4) K) ≃ₐ[K] Field := by
  let e : FractionRing (MvPolynomial (Fin 3 × Fin 4) K) ≃ₐ[K]
      IntermediateField.adjoin K (Set.range (fun p : Fin 3 × Fin 4 =>
        jet (ordinaryCompanion 5 p.1.val) p.2.val)) :=
    twelve_laurent_jets_independent.aevalEquivField
  let f : IntermediateField.adjoin K (Set.range (fun p : Fin 3 × Fin 4 =>
      jet (ordinaryCompanion 5 p.1.val) p.2.val)) ≃ₐ[K] Field :=
    IntermediateField.equivOfEq twelve_laurent_jets_generate
  exact e.trans f

/-- Each companion contributes exactly four degrees in every injective
ordering, including increasing canonical companion order. -/
theorem relativeDepth_eq_four (ord : CompanionIndex labels → ℕ)
    (hinj : Function.Injective ord) (i : CompanionIndex labels) :
    relativeDepth ord i = 4 := by
  have h := relativeDepth_eq_order_of_total ord hinj (by
    rw [trdeg_twelve]
    norm_num [labels,Label.width,Label.order]) i
  have hi : i.1.val = Label.ordinary 2 := i.1.property
  simpa only [hi,Label.order,Nat.reduceAdd,Nat.reduceDiv,Nat.reducePow] using h

/-- The exact relative increments agree with the manuscript's prescribed
lengths for every canonical fifth-power companion. -/
theorem relativeDepth_eq_prescribed (ord : CompanionIndex labels → ℕ)
    (hinj : Function.Injective ord) (i : CompanionIndex labels) :
    relativeDepth ord i = jetLength i := by
  rw [relativeDepth_eq_four ord hinj i]
  obtain ⟨j,rfl⟩ := row_surjective i
  fin_cases j <;> rfl

/-- Theorem 12.1's successive-degree assertion for the ordinary
fifth-power singleton, with its specified derivative lengths. -/
theorem prescribed_increments (ord : CompanionIndex labels → ℕ)
    (hinj : Function.Injective ord) :
    Increments K (derivatives (t := labels)) ord jetLength := by
  have he : relativeDepth ord = jetLength (t := labels) :=
    funext (relativeDepth_eq_prescribed ord hinj)
  simpa only [he] using relativeDepth_increments ord

/-- Theorem 12.1's original initial-tuple formulation for the ordinary
fifth-power singleton. -/
theorem prescribed_transcendenceBasis : IsTranscendenceBasis K
    (initialTuple K (derivatives (t := labels)) jetLength) :=
  (prescribed_increments singletonOrder (singletonOrder_injective (Label.ordinary 2))).basis
    laurentD (singletonOrder_injective (Label.ordinary 2)) stable_ratfunc
    (fun _i k => laurentD_jet _ k)

end
end BinomialPowerSums.FifthCompanionJets
