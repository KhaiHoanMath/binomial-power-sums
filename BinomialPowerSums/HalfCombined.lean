import BinomialPowerSums.HalfStages
import BinomialPowerSums.HalfOtherSeeds
import BinomialPowerSums.QuarticJetLogAll
import BinomialPowerSums.HalfJetPair
import BinomialPowerSums.HalfHigher

/-! # A uniform two-jet bound at every exponent in either family

The first two jets of every companion at a fixed label are independent
over the rational function field. This remains true for every choice of
rational representatives of every basis of a minimum-order recurrence.
-/

namespace BinomialPowerSums.CompanionJets
open AperySpace FactorCriterion PrimeJet
open scoped LaurentSeries RatFunc
noncomputable section

local notation "K" => RatFunc ℂ

theorem first_alternating_pair : FirstAlternatingPair :=
  HalfBlocks.alternating_jets

theorem later_alternating_pairs : LaterAlternatingPairs :=
  fun _ _ hs hj hj' => HalfBlocks.alternating_jet_pair hs hj hj'

theorem alternating_lengths_ge_two {s : ℕ} (i : CompanionIndex {Label.alternating s}) :
    2 ≤ relativeDepth singletonOrder i :=
  alternating_lengths_ge_two_of_pairs first_alternating_pair later_alternating_pairs i

/-- Each relative degree in increasing row order is at least two. -/
theorem singleton_lengths_ge_two {f : Label} (i : CompanionIndex {f}) :
    2 ≤ relativeDepth singletonOrder i :=
  singleton_lengths_ge_two_of_pairs first_alternating_pair later_alternating_pairs i

theorem singleton_enumerated_bounds {f : Label} (i : CompanionIndex {f}) :
    2 ≤ relativeDepth enumeration i ∧ relativeDepth enumeration i ≤ f.order :=
  ⟨(singleton_lengths_ge_two i).trans_eq (singleton_enumeration_eq i).symm,
    (singleton_enumerated_lengths i).2⟩

/-- The differential field of the companions has transcendence
degree at least twice the number of companions. -/
theorem singleton_trdeg_lower (f : Label) :
    (↑(2*f.width) : Cardinal) ≤ Algebra.trdeg K (jetField {f}) :=
  singleton_trdeg_lower_of_pairs first_alternating_pair later_alternating_pairs f

theorem singleton_initial_pairs (f : Label) : AlgebraicIndependent K
    (fun a : CompanionIndex {f} × Fin 2 => derivatives a.1 a.2.val) :=
  singleton_initial_pairs_of_pairs first_alternating_pair later_alternating_pairs f

theorem companion_pairs (f : Label) : AlgebraicIndependent K
    (fun a : Fin f.width × Fin 2 => jet (f.companion a.1) a.2.val) :=
  companion_pairs_of_pairs first_alternating_pair later_alternating_pairs f

theorem alternating_initial_pairs (s : ℕ) : AlgebraicIndependent K
    (fun a : CompanionIndex {Label.alternating s} × Fin 2 => derivatives a.1 a.2.val) :=
  singleton_initial_pairs _

theorem alternating_trdeg_lower (s : ℕ) :
    (↑(2*(Label.alternating s).width) : Cardinal) ≤
      Algebra.trdeg K (jetField {Label.alternating s}) :=
  singleton_trdeg_lower _

theorem representative_pairs (f : Label)
    (B : Module.Basis (Fin f.width) ℚ f.solutions) (U : Fin f.width → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
    AlgebraicIndependent K (fun a : Fin f.width × Fin 2 => jet (U a.1) a.2.val) :=
  uniform_jets_representatives f 2 (companion_pairs f) B U hU

/-- For every minimum-order annihilator, all rational representatives
of any solution basis and all their first derivatives are jointly
algebraically independent. The exponent and family are arbitrary. -/
theorem minimal_recurrence_pairs (f : Label)
    (Q : Fin (f.width+1) → K) (hl : Q (Fin.last _) ≠ 0) (hf : Ann Q f.source)
    (B : Module.Basis (Fin f.width) ℚ (rationalSolutions Q)) (U : Fin f.width → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
    AlgebraicIndependent K (fun a : Fin f.width × Fin 2 => jet (U a.1) a.2.val) :=
  uniform_jets_minimal f 2 (companion_pairs f) Q hl hf B U hU

/-- A simultaneous version across arbitrary exponents at distinct
positive stages, subject to the first alternating index coming first
if present. All ordinary and alternating seeds and their derivatives
belong to the base field. -/
theorem distinct_stage_pairs {ι : Type} (F : ι → Label) (J : ∀ i, Fin (F i).width)
    (hpos : ∀ i, 0 < (J i).val)
    (hdist : Function.Injective (fun i ↦ stage (F i) (J i).val))
    (hmin : ∀ i, scale (F i) = 2 → (J i).val = 1 →
      ∀ b, stage (F i) (J i).val ≤ stage (F b) (J b).val) :
    AlgebraicIndependent (field seeds)
      (fun z : ι × Fin 2 ↦ jet ((F z.1).companion (J z.1)) z.2.val) :=
  distinct_stage_pairs_of_pairs first_alternating_pair later_alternating_pairs F J hpos hdist hmin

theorem same_scale_pairs {ι : Type} (F : ι → Label) (J : ∀ i, Fin (F i).width)
    (hpos : ∀ i, 0 < (J i).val) (hdist : Function.Injective (fun i ↦ (J i).val))
    (hscale : ∀ i b, scale (F i) = scale (F b)) :
    AlgebraicIndependent (field seeds)
      (fun z : ι × Fin 2 ↦ jet ((F z.1).companion (J z.1)) z.2.val) :=
  same_scale_pairs_of_pairs first_alternating_pair later_alternating_pairs F J hpos hdist hscale

/-- All positive pairs of an arbitrary label are independent even over
the differential field of all seeds of both types. -/
theorem positive_pairs_over_seeds (f : Label) : AlgebraicIndependent (field seeds)
    (fun z : {i : Fin f.width // 0 < i.val} × Fin 2 ↦ jet (f.companion z.1.val) z.2.val) :=
  same_scale_pairs (ι := {i : Fin f.width // 0 < i.val}) (fun _ ↦ f)
    (fun i ↦ i.val) (fun i ↦ i.property)
    (fun _ _ h ↦ Subtype.ext (Fin.ext h)) (fun _ _ ↦ rfl)

/-- Include all seeds and the first derivatives of the ordinary cubic,
ordinary quartic and alternating cubic simultaneously with the positive
pairs of any one label. -/
theorem positive_pairs_and_all_seeds (f : Label) : AlgebraicIndependent K
    (Sum.elim
      (fun z : {i : Fin f.width // 0 < i.val} × Fin 2 ↦ jet (f.companion z.1.val) z.2.val)
      QuarticJet.LogPair.selectedSeeds) :=
  QuarticJet.LogPair.with_rows (positive_pairs_over_seeds f)

/-- The two initial jets of all companions of one label are independent
over the field generated by every other seed value. -/
theorem companion_pairs_other_seeds (f : Label) :
    AlgebraicIndependent (field (Set.range (otherSeeds f)))
      (fun a : Fin f.width × Fin 2 ↦ jet (f.companion a.1) a.2.val) :=
  all_pairs_of_positive_pairs f (positive_pairs_over_seeds f)

/-- At every fixed exponent in either family one may use the values and
first derivatives of any basis of rational representatives, together
with every seed value outside that label, without any algebraic relation. -/
theorem minimal_recurrence_pairs_and_other_seeds (f : Label)
    (Q : Fin (f.width+1) → K) (hl : Q (Fin.last _) ≠ 0) (hf : Ann Q f.source)
    (B : Module.Basis (Fin f.width) ℚ (rationalSolutions Q)) (U : Fin f.width → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
    AlgebraicIndependent K (Sum.elim (fun a : Fin f.width × Fin 2 ↦ jet (U a.1) a.2.val)
      (otherSeeds f)) :=
  minimal_pairs_other_seeds_of_positive_pairs f (positive_pairs_over_seeds f) Q hl hf B U hU

end
end BinomialPowerSums.CompanionJets
