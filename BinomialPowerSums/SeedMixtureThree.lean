import BinomialPowerSums.SeedMixtureSeparation
import BinomialPowerSums.ThreeFamilyDerivativeTower

/-!
# Transcendence bases for mixed Franel, quartic and Dixon solutions

An observation is now the sum of three representatives, one from each
recurrence space. The individual summands need not be observed. The
two cubic equations have the same order. Their inequivalence permits
separation even in this case, so the projected rank formula determines
the exact transcendence increments in every ordering of the sums.
-/

namespace BinomialPowerSums.SeedMixture.Three

open CompanionJets Set RationalGermDerivativeFields ThreeFamilyDerivativeFields
open QuarticRepresentativeDerivativeFields
open scoped RatFunc LaurentSeries Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 10000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "C" => Label.solutions (Label.ordinary 0)
local notation "V" => Label.solutions (Label.ordinary 1)
local notation "D" => Label.solutions (Label.alternating 0)

local instance mixtureAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {ι : Type} (U W Z : ι → ℕ → ℚ)
  (hU : ∀ i, (U i : SequenceGerm) ∈ C)
  (hW : ∀ i, (W i : SequenceGerm) ∈ V)
  (hZ : ∀ i, (Z i : SequenceGerm) ∈ D)

include hU hW hZ in
theorem separate_fields : field (U+W+Z) = field (collection U W Z) := by
  let g : Fin 3 → Label := ![.ordinary 0,.ordinary 1,.alternating 0]
  let A : Fin 3 → ι → ℕ → ℚ := ![U,W,Z]
  have hg : Function.Injective g := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [g] at *
  have hA (j : Fin 3) (i : ι) : (A j i : SequenceGerm) ∈ (g j).solutions := by
    fin_cases j
    · exact hU i
    · exact hW i
    · exact hZ i
  have he : U+W+Z = fun i => ∑ j, A j i := by
    funext i
    rw [Fin.sum_univ_three]
    rfl
  rw [he,field_eq_iSup g hg A hA,collection,field_sum,field_sum]
  apply le_antisymm
  · apply iSup_le
    intro j
    fin_cases j
    · exact le_sup_left
    · exact le_sup_left.trans le_sup_right
    · exact le_sup_right.trans le_sup_right
  · exact sup_le (le_iSup (fun j => field (A j)) 0)
      (sup_le (le_iSup (fun j => field (A j)) 1) (le_iSup (fun j => field (A j)) 2))

variable [Fintype ι]
include hU hW hZ

theorem coordinates : HasCoordinates (field (U+W+Z)) (degree U W Z) := by
  rw [separate_fields U W Z hU hW hZ]
  exact ThreeFamilyDerivativeFields.family_coordinates U W Z hU hW hZ

theorem trdeg : Algebra.trdeg K (field (U+W+Z)) = degree U W Z :=
  (coordinates U W Z hU hW hZ).trdeg

theorem rank_formula : Algebra.trdeg K (field (U+W+Z)) = ↑(2*germRank U +
    (3*germRank W - if (seed : SequenceGerm) ∈ germSpan W then 1 else 0) +
      if germSpan Z = ⊥ then 0 else 2) := by
  rw [trdeg U W Z hU hW hZ,degree_eq_rank_formula U W Z hW]

def projectedDegree (s : Set ι) := degree (subfamily U s) (subfamily W s) (subfamily Z s)

theorem prefix_trdeg (s : Set ι) :
    Algebra.trdeg K (field (subfamily (U+W+Z) s)) = projectedDegree U W Z s :=
  trdeg _ _ _ (fun i => hU i.val) (fun i => hW i.val) (fun i => hZ i.val)

variable (ord : ι → ℕ) (hi : Function.Injective ord)

def length (i : ι) := projectedDegree U W Z {j | ord j ≤ ord i} - projectedDegree U W Z {j | ord j < ord i}

include hi

theorem exact_increments :
    Increments K (fun i => jet ((U+W+Z) i)) ord (length U W Z ord) := by
  intro i
  let E := previous K (fun j => jet ((U+W+Z) j)) ord i
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L :=
    .of_algebraMap_eq (R := K) (S := E) (A := L) (fun _ => rfl)
  let T : IntermediateField E L := IntermediateField.adjoin E (range (jet ((U+W+Z) i)))
  have hE : Algebra.trdeg K E = projectedDegree U W Z {j | ord j < ord i} := by
    change Algebra.trdeg K (IntermediateField.adjoin K
      (rows (fun j => jet ((U+W+Z) j)) {j | ord j < ord i})) = _
    rw [← subfamily_field]
    exact prefix_trdeg U W Z hU hW hZ _
  have he : T.restrictScalars K = field (subfamily (U+W+Z) {j | ord j ≤ ord i}) := by
    rw [subfamily_field,through_rows (U+W+Z) ord hi i,← IntermediateField.adjoin_adjoin_left]
    rfl
  have hT : Algebra.trdeg K (T.restrictScalars K) =
      projectedDegree U W Z {j | ord j ≤ ord i} := by
    rw [he]
    exact prefix_trdeg U W Z hU hW hZ _
  exact relative_trdeg_of_restrictScalars (R := K) (A := L) E T hE hT

/-- A transcendence basis made entirely of initial derivatives of the
observed sums. Repetitions and arbitrary finite initial changes are allowed. -/
theorem transcendence_basis :
    IsTranscendenceBasis K (initialTuple K (fun i => jet ((U+W+Z) i)) (length U W Z ord)) :=
  CompanionJets.Increments.basis («K» := K) («L» := L)
    (y := fun i => jet ((U+W+Z) i)) (ord := ord) (s := length U W Z ord) («D» := laurentD)
    (exact_increments U W Z hU hW hZ ord hi) hi stable_ratfunc
    (fun i k => laurentD_jet ((U+W+Z) i) k)

theorem independent_jets :
    AlgebraicIndependent K (fun p : Σ i, Fin (length U W Z ord i) =>
      jet ((U+W+Z) p.1) p.2.val) :=
  CompanionJets.Increments.independent («K» := K) («L» := L)
    (y := fun i => jet ((U+W+Z) i)) (ord := ord) (s := length U W Z ord) («D» := laurentD)
    (exact_increments U W Z hU hW hZ ord hi) hi stable_ratfunc
    (fun i k => laurentD_jet ((U+W+Z) i) k)

end
end BinomialPowerSums.SeedMixture.Three
