import BinomialPowerSums.ThreeFamilyDerivativeFields

/-!
# Complete derivative bases in every three-family interleaving

The tags specify ordinary cubic, ordinary quartic, and signed cubic
recurrence germs. Exact degree differences for every finite prefix select
the initial derivative blocks. Their union is a complete transcendence
basis for the field retaining all derivatives of every input row.
-/

namespace BinomialPowerSums.ThreeFamilyDerivativeFields

open CompanionJets Filter Set RationalGermDerivativeFields
open QuarticRepresentativeDerivativeFields
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 3000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

local instance threeTowerFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

inductive FamilyKind
  | ordinaryCubic
  | ordinaryQuartic
  | alternatingCubic
  deriving DecidableEq

def space : FamilyKind → Submodule ℚ SequenceGerm
  | .ordinaryCubic => Label.solutions (.ordinary 0)
  | .ordinaryQuartic => Label.solutions (.ordinary 1)
  | .alternatingCubic => Label.solutions (.alternating 0)

def part {ι : Type} (U : ι → ℕ → ℚ) (tag : ι → FamilyKind) (s : Set ι)
    (k : FamilyKind) : {i // i ∈ s ∧ tag i = k} → ℕ → ℚ :=
  subfamily U {i | i ∈ s ∧ tag i = k}

def prefixDegree {ι : Type} (U : ι → ℕ → ℚ) (tag : ι → FamilyKind) (s : Set ι) : ℕ :=
  degree (part U tag s .ordinaryCubic) (part U tag s .ordinaryQuartic)
    (part U tag s .alternatingCubic)

theorem field_partition {ι : Type} (U : ι → ℕ → ℚ) (tag : ι → FamilyKind) (s : Set ι) :
    field (subfamily U s) = field (collection
      (part U tag s .ordinaryCubic) (part U tag s .ordinaryQuartic)
      (part U tag s .alternatingCubic)) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨⟨i,hi⟩,k⟩,rfl⟩
    cases ht : tag i with
    | ordinaryCubic =>
      exact IntermediateField.subset_adjoin K _ ⟨(Sum.inl ⟨i,hi,ht⟩,k),rfl⟩
    | ordinaryQuartic =>
      exact IntermediateField.subset_adjoin K _ ⟨(Sum.inr (Sum.inl ⟨i,hi,ht⟩),k),rfl⟩
    | alternatingCubic =>
      exact IntermediateField.subset_adjoin K _ ⟨(Sum.inr (Sum.inr ⟨i,hi,ht⟩),k),rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨p,k⟩,rfl⟩
    rcases p with i | p
    · exact IntermediateField.subset_adjoin K _ ⟨(⟨i.val,i.property.1⟩,k),rfl⟩
    · rcases p with i | i
      · exact IntermediateField.subset_adjoin K _ ⟨(⟨i.val,i.property.1⟩,k),rfl⟩
      · exact IntermediateField.subset_adjoin K _ ⟨(⟨i.val,i.property.1⟩,k),rfl⟩

theorem prefix_coordinates {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (tag : ι → FamilyKind)
    (hU : ∀ i, (U i : SequenceGerm) ∈ space (tag i)) (s : Set ι) :
    HasCoordinates (field (subfamily U s)) (prefixDegree U tag s) := by
  classical
  rw [field_partition]
  apply family_coordinates
  all_goals
    intro i
    have h := hU i.val
    rw [i.property.2] at h
    exact h

theorem prefix_trdeg {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (tag : ι → FamilyKind)
    (hU : ∀ i, (U i : SequenceGerm) ∈ space (tag i)) (s : Set ι) :
    Algebra.trdeg K (field (subfamily U s)) = prefixDegree U tag s :=
  (prefix_coordinates U tag hU s).trdeg

def stepLength {ι : Type} (U : ι → ℕ → ℚ) (tag : ι → FamilyKind)
    (ord : ι → ℕ) (i : ι) : ℕ :=
  prefixDegree U tag {j | ord j ≤ ord i} - prefixDegree U tag {j | ord j < ord i}

/-- The degree formula applies before and after each tagged row,
retaining all previous derivatives in the base field. -/
theorem exact_increments {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (tag : ι → FamilyKind)
    (hU : ∀ i, (U i : SequenceGerm) ∈ space (tag i))
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    Increments K (fun i => jet (U i)) ord (stepLength U tag ord) := by
  classical
  intro i
  let E : IntermediateField K L := previous K (fun j => jet (U j)) ord i
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L :=
    .of_algebraMap_eq (R := K) (S := E) (A := L) (fun _ => rfl)
  let T : IntermediateField E L := IntermediateField.adjoin E (range (jet (U i)))
  have hE : Algebra.trdeg K E = prefixDegree U tag {j | ord j < ord i} := by
    change Algebra.trdeg K (IntermediateField.adjoin K
      (rows (fun j => jet (U j)) {j | ord j < ord i})) = _
    rw [← subfamily_field]
    exact prefix_trdeg U tag hU _
  have he : T.restrictScalars K = field (subfamily U {j | ord j ≤ ord i}) := by
    rw [subfamily_field,through_rows U ord hinj i,← IntermediateField.adjoin_adjoin_left]
    rfl
  have hT : Algebra.trdeg K (T.restrictScalars K) =
      prefixDegree U tag {j | ord j ≤ ord i} := by
    rw [he]
    exact prefix_trdeg U tag hU _
  exact relative_trdeg_of_restrictScalars (R := K) (A := L) E T hE hT

theorem successive_jets_independent {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (tag : ι → FamilyKind)
    (hU : ∀ i, (U i : SequenceGerm) ∈ space (tag i))
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    AlgebraicIndependent K (fun z : Σ i, Fin (stepLength U tag ord i) =>
      jet (U z.1) z.2.val) :=
  CompanionJets.Increments.independent («K» := K) («L» := L)
    (y := fun i => jet (U i)) (ord := ord) (s := stepLength U tag ord) (D := laurentD)
    (exact_increments U tag hU ord hinj) hinj stable_ratfunc
    (fun i k => laurentD_jet (U i) k)

/-- Complete initial-derivative transcendence bases for arbitrary finite
dependent families in every injective ordering of all three recurrences. -/
theorem successive_transcendenceBasis {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (tag : ι → FamilyKind)
    (hU : ∀ i, (U i : SequenceGerm) ∈ space (tag i))
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    IsTranscendenceBasis K (initialTuple K (fun i => jet (U i)) (stepLength U tag ord)) :=
  CompanionJets.Increments.basis («K» := K) («L» := L)
    (y := fun i => jet (U i)) (ord := ord) (s := stepLength U tag ord) (D := laurentD)
    (exact_increments U tag hU ord hinj) hinj stable_ratfunc
    (fun i k => laurentD_jet (U i) k)

theorem sum_lengths {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (tag : ι → FamilyKind)
    (hU : ∀ i, (U i : SequenceGerm) ∈ space (tag i))
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    (∑ i, stepLength U tag ord i) = prefixDegree U tag Set.univ := by
  have h := (exact_increments U tag hU ord hinj).total hinj
  have ht := prefix_trdeg U tag hU Set.univ
  rw [subfamily_field] at ht
  exact_mod_cast h.symm.trans ht

end
end BinomialPowerSums.ThreeFamilyDerivativeFields
