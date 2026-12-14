import BinomialPowerSums.QuarticRepresentativeSpanClassification

/-!
# Prescribed successive derivative bases for finite quartic families

At every step, subtract the degrees of the preceding and enlarged rational
germ spans. The resulting exact relative degrees select initial derivatives
which form a transcendence basis of the complete field. Dependent families,
zero germs, arbitrary orders of adjunction, and finite prefixes are included.
-/

namespace BinomialPowerSums.QuarticRepresentativeDerivativeFields

open CompanionJets Filter Set RationalGermDerivativeFields
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 3000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "V" => Label.solutions (Label.ordinary 1)

local instance towerFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

def subfamily {ι : Type} (U : ι → ℕ → ℚ) (s : Set ι) : s → ℕ → ℚ := fun i => U i.val

theorem subfamily_field {ι : Type} (U : ι → ℕ → ℚ) (s : Set ι) :
    field (subfamily U s) = IntermediateField.adjoin K (rows (fun i => jet (U i)) s) := by
  apply congrArg (IntermediateField.adjoin K)
  ext x
  constructor
  · rintro ⟨⟨⟨i,hi⟩,n⟩,h⟩
    exact ⟨i,hi,n,h⟩
  · rintro ⟨i,hi,n,h⟩
    exact ⟨(⟨i,hi⟩,n),h⟩

/-- The number of initial derivatives selected at a step is the exact
increase in the seed-sensitive degree of its rational germ span. -/
def stepLength {ι : Type} (U : ι → ℕ → ℚ) (ord : ι → ℕ) (i : ι) : ℕ :=
  spanDegree (subfamily U {j | ord j ≤ ord i}) -
    spanDegree (subfamily U {j | ord j < ord i})

theorem through_rows {ι : Type} (U : ι → ℕ → ℚ) (ord : ι → ℕ)
    (hinj : Function.Injective ord) (i : ι) :
    rows (fun j => jet (U j)) {j | ord j ≤ ord i} =
      rows (fun j => jet (U j)) {j | ord j < ord i} ∪ range (jet (U i)) := by
  ext x
  constructor
  · rintro ⟨j,hj,n,rfl⟩
    rcases lt_or_eq_of_le (show ord j ≤ ord i from hj) with h | h
    · exact Or.inl ⟨j,h,n,rfl⟩
    · exact Or.inr ⟨n,by rw [hinj h]⟩
  · rintro (⟨j,hj,n,rfl⟩ | ⟨n,rfl⟩)
    · exact ⟨j,(show ord j < ord i from hj).le,n,rfl⟩
    · exact ⟨i,le_refl (ord i),n,rfl⟩

/-- Exact successive relative transcendence degrees for every injectively
ordered finite rational family from the actual quartic recurrence space. -/
theorem exact_increments {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V)
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    Increments K (fun i => jet (U i)) ord (stepLength U ord) := by
  classical
  intro i
  let E : IntermediateField K L := previous K (fun j => jet (U j)) ord i
  let : Algebra K E := E.toSubalgebra.algebra
  let : IsScalarTower K E L :=
    .of_algebraMap_eq (R := K) (S := E) (A := L) (fun _ => rfl)
  let T : IntermediateField E L := IntermediateField.adjoin E (range (jet (U i)))
  have hE : Algebra.trdeg K E = spanDegree (subfamily U {j | ord j < ord i}) := by
    change Algebra.trdeg K (IntermediateField.adjoin K
      (rows (fun j => jet (U j)) {j | ord j < ord i})) = _
    rw [← subfamily_field]
    exact family_trdeg _ (fun j => hU j.val)
  have he : T.restrictScalars K = field (subfamily U {j | ord j ≤ ord i}) := by
    rw [subfamily_field,through_rows U ord hinj i,← IntermediateField.adjoin_adjoin_left]
    rfl
  have hT : Algebra.trdeg K (T.restrictScalars K) =
      spanDegree (subfamily U {j | ord j ≤ ord i}) := by
    rw [he]
    exact family_trdeg _ (fun j => hU j.val)
  exact relative_trdeg_of_restrictScalars (R := K) (A := L) E T hE hT

/-- The prescribed initial blocks are jointly algebraically independent,
even when some representatives contribute no new derivative coordinate. -/
theorem successive_jets_independent {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V)
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    AlgebraicIndependent K (fun z : Σ i, Fin (stepLength U ord i) =>
      jet (U z.1) z.2.val) :=
  CompanionJets.Increments.independent («K» := K) («L» := L)
    (y := fun i => jet (U i)) (ord := ord) (s := stepLength U ord) (D := laurentD)
    (exact_increments U hU ord hinj) hinj stable_ratfunc
    (fun i k => laurentD_jet (U i) k)

/-- Theorem 12.1's complete derivative-basis conclusion for any finite
rational quartic family, with its exact successive step lengths. -/
theorem successive_transcendenceBasis {ι : Type} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V)
    (ord : ι → ℕ) (hinj : Function.Injective ord) :
    IsTranscendenceBasis K
      (initialTuple K (fun i => jet (U i)) (stepLength U ord)) :=
  CompanionJets.Increments.basis («K» := K) («L» := L)
    (y := fun i => jet (U i)) (ord := ord) (s := stepLength U ord) (D := laurentD)
    (exact_increments U hU ord hinj) hinj stable_ratfunc
    (fun i k => laurentD_jet (U i) k)

end
end BinomialPowerSums.QuarticRepresentativeDerivativeFields
