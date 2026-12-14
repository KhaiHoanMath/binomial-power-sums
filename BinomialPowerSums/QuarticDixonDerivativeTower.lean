import BinomialPowerSums.QuarticDixonDerivativeFields

/-!
# Complete derivative bases in every mixed quartic--signed-cubic order

A Boolean tag records the actual recurrence space of each representative.
Every finite prefix has the degree supplied by its quartic germ span and
the presence of a nonzero signed cubic germ. The exact increases select
initial derivative blocks forming a transcendence basis, in any injective
order. No independence of the input sequence germs is required.
-/

namespace BinomialPowerSums.QuarticRepresentativeDerivativeFields

open CompanionJets Filter Set RationalGermDerivativeFields
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 3000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

local instance mixedTowerFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- False denotes the ordinary quartic recurrence; true the signed cubic. -/
def mixedSpace : Bool → Submodule ℚ SequenceGerm
  | false => Label.solutions (Label.ordinary 1)
  | true => Label.solutions (Label.alternating 0)

def quarticPart {ι : Type} (U : ι → ℕ → ℚ) (tag : ι → Bool) (s : Set ι) :
    {i // i ∈ s ∧ tag i = false} → ℕ → ℚ :=
  subfamily U {i | i ∈ s ∧ tag i = false}

def dixonPart {ι : Type} (U : ι → ℕ → ℚ) (tag : ι → Bool) (s : Set ι) :
    {i // i ∈ s ∧ tag i = true} → ℕ → ℚ :=
  subfamily U {i | i ∈ s ∧ tag i = true}

def mixedDegree {ι : Type} (U : ι → ℕ → ℚ) (tag : ι → Bool) (s : Set ι) : ℕ :=
  mixedSpanDegree (quarticPart U tag s) (dixonPart U tag s)

theorem mixed_field_partition {ι : Type} (U : ι → ℕ → ℚ) (tag : ι → Bool) (s : Set ι) :
    field (subfamily U s) = field (Sum.elim (quarticPart U tag s) (dixonPart U tag s)) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨⟨i,hi⟩,k⟩,rfl⟩
    cases ht : tag i with
    | false =>
      exact IntermediateField.subset_adjoin K _ ⟨(Sum.inl ⟨i,hi,ht⟩,k),rfl⟩
    | true =>
      exact IntermediateField.subset_adjoin K _ ⟨(Sum.inr ⟨i,hi,ht⟩,k),rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i|i,k⟩,rfl⟩
    · exact IntermediateField.subset_adjoin K _ ⟨(⟨i.val,i.property.1⟩,k),rfl⟩
    · exact IntermediateField.subset_adjoin K _ ⟨(⟨i.val,i.property.1⟩,k),rfl⟩

theorem mixed_subset_coordinates {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (tag : ι → Bool)
    (hU : ∀ i, (U i : SequenceGerm) ∈ mixedSpace (tag i)) (s : Set ι) :
    HasCoordinates (field (subfamily U s)) (mixedDegree U tag s) := by
  classical
  rw [mixed_field_partition]
  apply mixed_family_coordinates
  · intro i
    have h := hU i.val
    rw [i.property.2] at h
    exact h
  · intro i
    have h := hU i.val
    rw [i.property.2] at h
    exact h

theorem mixed_subset_trdeg {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (tag : ι → Bool)
    (hU : ∀ i, (U i : SequenceGerm) ∈ mixedSpace (tag i)) (s : Set ι) :
    Algebra.trdeg K (field (subfamily U s)) = mixedDegree U tag s :=
  (mixed_subset_coordinates U tag hU s).trdeg

/-- Exact relative length of the initial derivative block of a tagged row. -/
def mixedStepLength {ι : Type} (U : ι → ℕ → ℚ) (tag : ι → Bool)
    (ord : ι → ℕ) (i : ι) : ℕ :=
  mixedDegree U tag {j | ord j ≤ ord i} - mixedDegree U tag {j | ord j < ord i}

/-- Every injective interleaving of the two actual recurrence spaces has
the exact successive relative degrees computed from its germ-span prefixes. -/
theorem mixed_exact_increments {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (tag : ι → Bool)
    (hU : ∀ i, (U i : SequenceGerm) ∈ mixedSpace (tag i))
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    Increments K (fun i => jet (U i)) ord (mixedStepLength U tag ord) := by
  classical
  intro i
  let E : IntermediateField K L := previous K (fun j => jet (U j)) ord i
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L :=
    .of_algebraMap_eq (R := K) (S := E) (A := L) (fun _ => rfl)
  let T : IntermediateField E L := IntermediateField.adjoin E (range (jet (U i)))
  have hE : Algebra.trdeg K E = mixedDegree U tag {j | ord j < ord i} := by
    change Algebra.trdeg K (IntermediateField.adjoin K
      (rows (fun j => jet (U j)) {j | ord j < ord i})) = _
    rw [← subfamily_field]
    exact mixed_subset_trdeg U tag hU _
  have he : T.restrictScalars K = field (subfamily U {j | ord j ≤ ord i}) := by
    rw [subfamily_field,through_rows U ord hinj i,← IntermediateField.adjoin_adjoin_left]
    rfl
  have hT : Algebra.trdeg K (T.restrictScalars K) =
      mixedDegree U tag {j | ord j ≤ ord i} := by
    rw [he]
    exact mixed_subset_trdeg U tag hU _
  exact relative_trdeg_of_restrictScalars (R := K) (A := L) E T hE hT

theorem mixed_successive_jets_independent {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (tag : ι → Bool)
    (hU : ∀ i, (U i : SequenceGerm) ∈ mixedSpace (tag i))
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    AlgebraicIndependent K (fun z : Σ i, Fin (mixedStepLength U tag ord i) =>
      jet (U z.1) z.2.val) :=
  CompanionJets.Increments.independent («K» := K) («L» := L)
    (y := fun i => jet (U i)) (ord := ord) (s := mixedStepLength U tag ord) (D := laurentD)
    (mixed_exact_increments U tag hU ord hinj) hinj stable_ratfunc
    (fun i k => laurentD_jet (U i) k)

/-- Complete prescribed derivative bases for all finite rational quartic
and signed cubic families, including dependent rows and arbitrary prefixes. -/
theorem mixed_successive_transcendenceBasis {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (tag : ι → Bool)
    (hU : ∀ i, (U i : SequenceGerm) ∈ mixedSpace (tag i))
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    IsTranscendenceBasis K
      (initialTuple K (fun i => jet (U i)) (mixedStepLength U tag ord)) :=
  CompanionJets.Increments.basis («K» := K) («L» := L)
    (y := fun i => jet (U i)) (ord := ord) (s := mixedStepLength U tag ord) (D := laurentD)
    (mixed_exact_increments U tag hU ord hinj) hinj stable_ratfunc
    (fun i k => laurentD_jet (U i) k)

theorem mixed_sum_lengths {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (tag : ι → Bool)
    (hU : ∀ i, (U i : SequenceGerm) ∈ mixedSpace (tag i))
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    (∑ i, mixedStepLength U tag ord i) = mixedDegree U tag Set.univ := by
  have h := (mixed_exact_increments U tag hU ord hinj).total hinj
  have ht := mixed_subset_trdeg U tag hU Set.univ
  rw [subfamily_field] at ht
  exact_mod_cast h.symm.trans ht

end
end BinomialPowerSums.QuarticRepresentativeDerivativeFields
