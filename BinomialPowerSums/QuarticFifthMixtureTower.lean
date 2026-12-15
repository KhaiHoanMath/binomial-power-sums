import BinomialPowerSums.QuarticFifthMixtures
import BinomialPowerSums.QuarticRepresentativeDerivativeTower

/-!
# Successive derivative bases of quartic and fifth-power sums

The projected rank formula determines the exact block length for each
observed sum. Only derivatives of these sums enter the basis.
-/

namespace BinomialPowerSums.QuarticFifthSpans

open CompanionJets Filter Set RationalGermDerivativeFields
open QuarticRepresentativeDerivativeFields
open scoped LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 10000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "V" => Label.solutions (Label.ordinary 1)
local notation "F5" => Label.solutions (Label.ordinary 2)

local instance mixtureTowerAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

def prefixDegree {ι : Type} (U W : ι → ℕ → ℚ) (s : Set ι) :=
  degree (subfamily U s) (subfamily W s)

theorem prefix_trdeg {ι : Type} [Fintype ι] (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5)
    (s : Set ι) :
    Algebra.trdeg K (field (subfamily (U+W) s)) = prefixDegree U W s :=
  mixture_trdeg (subfamily U s) (subfamily W s) (fun i => hU i.val) (fun i => hW i.val)

def stepLength {ι : Type} (U W : ι → ℕ → ℚ)
    (ord : ι → ℕ) (i : ι) : ℕ :=
  prefixDegree U W {j | ord j ≤ ord i} - prefixDegree U W {j | ord j < ord i}

/-- The degree formula applies before and after each mixture,
retaining all previous derivatives in the base field. -/
theorem exact_increments {ι : Type} [Fintype ι]
    (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5)
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    Increments K (fun i => jet ((U+W) i)) ord (stepLength U W ord) := by
  classical
  intro i
  let E : IntermediateField K L := previous K (fun j => jet ((U+W) j)) ord i
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L :=
    .of_algebraMap_eq (R := K) (S := E) (A := L) (fun _ => rfl)
  let T : IntermediateField E L := IntermediateField.adjoin E (range (jet ((U+W) i)))
  have hE : Algebra.trdeg K E = prefixDegree U W {j | ord j < ord i} := by
    change Algebra.trdeg K (IntermediateField.adjoin K
      (rows (fun j => jet ((U+W) j)) {j | ord j < ord i})) = _
    rw [← subfamily_field]
    exact prefix_trdeg U W hU hW _
  have he : T.restrictScalars K = field (subfamily (U+W) {j | ord j ≤ ord i}) := by
    rw [subfamily_field,through_rows (U+W) ord hinj i,← IntermediateField.adjoin_adjoin_left]
    rfl
  have hT : Algebra.trdeg K (T.restrictScalars K) =
      prefixDegree U W {j | ord j ≤ ord i} := by
    rw [he]
    exact prefix_trdeg U W hU hW _
  exact relative_trdeg_of_restrictScalars (R := K) (A := L) E T hE hT

theorem successive_jets_independent {ι : Type} [Fintype ι]
    (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5)
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    AlgebraicIndependent K (fun z : Σ i, Fin (stepLength U W ord i) =>
      jet ((U+W) z.1) z.2.val) :=
  CompanionJets.Increments.independent («K» := K) («L» := L)
    (y := fun i => jet ((U+W) i)) (ord := ord) (s := stepLength U W ord) (D := laurentD)
    (exact_increments U W hU hW ord hinj) hinj stable_ratfunc
    (fun i k => laurentD_jet ((U+W) i) k)

/-- Complete initial-derivative transcendence bases for arbitrary finite
dependent families in every injective ordering of the observed sums. -/
theorem successive_transcendenceBasis {ι : Type} [Fintype ι]
    (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5)
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    IsTranscendenceBasis K (initialTuple K (fun i => jet ((U+W) i)) (stepLength U W ord)) :=
  CompanionJets.Increments.basis («K» := K) («L» := L)
    (y := fun i => jet ((U+W) i)) (ord := ord) (s := stepLength U W ord) (D := laurentD)
    (exact_increments U W hU hW ord hinj) hinj stable_ratfunc
    (fun i k => laurentD_jet ((U+W) i) k)

theorem sum_lengths {ι : Type} [Fintype ι]
    (U W : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ F5)
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    (∑ i, stepLength U W ord i) = prefixDegree U W Set.univ := by
  have h := (exact_increments U W hU hW ord hinj).total hinj
  have ht := prefix_trdeg U W hU hW Set.univ
  rw [subfamily_field] at ht
  exact_mod_cast h.symm.trans ht

end
end BinomialPowerSums.QuarticFifthSpans
