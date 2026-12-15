import BinomialPowerSums.GeneralCompanionAnchorInfinite
import BinomialPowerSums.InfiniteCompanionGermFields

/-!
# Finite rational germ families in the entire anchor companion span

One ordinary exponent at least five contributes every positive companion;
an arbitrary family of other distinct ordinary exponents contributes one
individually prescribed positive companion each. All labeled ordinary and
alternating seeds are included. Every finite family in their joint rational
germ span has a rational value field whose degree is exactly its germ rank.
These statements concern generating-series values, without adjoining their
derivatives.
-/

namespace BinomialPowerSums.Coincident.GeneralCompanionAnchor.Germs

open CompanionJets Companions RationalGermDerivativeFields MixedCompanionGermFields
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

local instance valueFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

local instance valueFractionAlgebra (n : ℕ) :
    Algebra K (FractionRing (MvPolynomial (Fin n) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin n) K)

variable {α : Type*} (anchor : ℕ) (r j : α → ℕ)

/-- The entire positive anchor family, one prescribed companion per other
exponent, and every labeled seed (both signs, exponents at least three). -/
def canonical : ((ℕ ⊕ α) ⊕ Label) → ℕ → ℚ :=
  Sum.elim (Sum.elim (fun n => ordinaryCompanion anchor (n+1))
    (fun i => ordinaryCompanion (r i) (j i)))
    (fun f => f.companion f.seedIndex)

def jointSpace : Submodule ℚ SequenceGerm :=
  germSpan (canonical anchor r j)

variable (hanchor : 5 ≤ anchor) (hr : ∀ i,5 ≤ r i)
  (hinj : Function.Injective r) (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,0 < j i)

include hanchor hr hinj hne hj

theorem canonical_independent :
    AlgebraicIndependent K (fun i => series (canonical anchor r j i)) := by
  convert Positive.all_indices_and_variable_indices_and_all_seeds
    anchor hanchor r j hr hinj hne hj using 1
  funext i
  rcases i with (n|i)|f <;> rfl

/-- Exact dependence criterion for arbitrary finite mixtures in the
infinite joint span, including changes to arbitrary finite prefixes. -/
theorem algebraicIndependent_iff {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace anchor r j) :
    AlgebraicIndependent K (fun i => series (U i)) ↔
      LinearIndependent ℚ (fun i => (U i : SequenceGerm)) :=
  MixedCompanionGermFields.Infinite.series_independent_iff (canonical anchor r j)
    (canonical_independent anchor r j hanchor hr hinj hne hj) U hU

theorem coordinates {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace anchor r j) :
    QuarticRepresentativeDerivativeFields.HasCoordinates (valueField U) (germRank U) :=
  MixedCompanionGermFields.Infinite.family_coordinates (canonical anchor r j)
    (canonical_independent anchor r j hanchor hr hinj hne hj) U hU

theorem trdeg {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace anchor r j) :
    Algebra.trdeg K (valueField U) = germRank U :=
  MixedCompanionGermFields.Infinite.family_trdeg (canonical anchor r j)
    (canonical_independent anchor r j hanchor hr hinj hne hj) U hU

theorem rational {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace anchor r j) :
    Nonempty (FractionRing (MvPolynomial (Fin (germRank U)) K) ≃ₐ[K] valueField U) :=
  MixedCompanionGermFields.Infinite.family_rational (canonical anchor r j)
    (canonical_independent anchor r j hanchor hr hinj hne hj) U hU

theorem membership_iff {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace anchor r j)
    (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ jointSpace anchor r j) :
    series u ∈ valueField U ↔ (u : SequenceGerm) ∈ germSpan U :=
  MixedCompanionGermFields.Infinite.series_mem_valueField_iff (canonical anchor r j)
    (canonical_independent anchor r j hanchor hr hinj hne hj) U hU u hu

theorem field_inclusion_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace anchor r j)
    (hV : ∀ i,(V i : SequenceGerm) ∈ jointSpace anchor r j) :
    valueField U ≤ valueField V ↔ germSpan U ≤ germSpan V :=
  MixedCompanionGermFields.Infinite.valueField_le_iff (canonical anchor r j)
    (canonical_independent anchor r j hanchor hr hinj hne hj) U V hU hV

theorem field_equality_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace anchor r j)
    (hV : ∀ i,(V i : SequenceGerm) ∈ jointSpace anchor r j) :
    valueField U = valueField V ↔ germSpan U = germSpan V :=
  MixedCompanionGermFields.Infinite.valueField_eq_iff (canonical anchor r j)
    (canonical_independent anchor r j hanchor hr hinj hne hj) U V hU hV

theorem relative_degree {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace anchor r j)
    (hV : ∀ i,(V i : SequenceGerm) ∈ jointSpace anchor r j)
    (h : germSpan U ≤ germSpan V) :
    Algebra.trdeg (valueField U)
      (IntermediateField.extendScalars (valueField_le_of_germSpan_le U V h)) =
      ↑(germRank V-germRank U) :=
  MixedCompanionGermFields.Infinite.relative_trdeg (canonical anchor r j)
    (canonical_independent anchor r j hanchor hr hinj hne hj) U V hU hV h

end
end BinomialPowerSums.Coincident.GeneralCompanionAnchor.Germs
