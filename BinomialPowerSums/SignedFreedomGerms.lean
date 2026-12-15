import BinomialPowerSums.SignedFreedomSchedule
import BinomialPowerSums.InfiniteCompanionGermFields

/-!
# Rational mixtures of signed schedules and seeds

For finite lists of arbitrary rational combinations up to eventual
equality, germ rank computes the transcendence degree. Germ spans
also decide membership and equality of the generated value fields.
-/

namespace BinomialPowerSums.SignedFreedom.Germs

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

variable {S : Set (ℕ × ℕ)}

/-- Every scheduled positive signed row and the entire seed family. -/
def canonical (S : Set (ℕ × ℕ)) : S ⊕ Label → ℕ → ℚ :=
  Sum.elim (fun z => alternatingCompanion z.val.1 z.val.2)
    (fun f => f.companion f.seedIndex)

def jointSpace (S : Set (ℕ × ℕ)) : Submodule ℚ SequenceGerm :=
  germSpan (canonical S)

variable (h : Schedule S)
include h

theorem canonical_independent :
    AlgebraicIndependent K (fun i => series (canonical S i)) := by
  convert signed_schedule_with_seeds h using 1
  funext i
  rcases i with z|f <;> rfl

/-- Exact dependence criterion for arbitrary finite mixtures in the
infinite joint span, including changes to arbitrary finite prefixes. -/
theorem algebraicIndependent_iff {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace S) :
    AlgebraicIndependent K (fun i => series (U i)) ↔
      LinearIndependent ℚ (fun i => (U i : SequenceGerm)) :=
  MixedCompanionGermFields.Infinite.series_independent_iff (canonical S)
    (canonical_independent h) U hU

theorem coordinates {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace S) :
    QuarticRepresentativeDerivativeFields.HasCoordinates (valueField U) (germRank U) :=
  MixedCompanionGermFields.Infinite.family_coordinates (canonical S)
    (canonical_independent h) U hU

theorem trdeg {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace S) :
    Algebra.trdeg K (valueField U) = germRank U :=
  MixedCompanionGermFields.Infinite.family_trdeg (canonical S)
    (canonical_independent h) U hU

theorem rational {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace S) :
    Nonempty (FractionRing (MvPolynomial (Fin (germRank U)) K) ≃ₐ[K] valueField U) :=
  MixedCompanionGermFields.Infinite.family_rational (canonical S)
    (canonical_independent h) U hU

theorem membership_iff {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace S)
    (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ jointSpace S) :
    series u ∈ valueField U ↔ (u : SequenceGerm) ∈ germSpan U :=
  MixedCompanionGermFields.Infinite.series_mem_valueField_iff (canonical S)
    (canonical_independent h) U hU u hu

theorem field_inclusion_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace S)
    (hV : ∀ i,(V i : SequenceGerm) ∈ jointSpace S) :
    valueField U ≤ valueField V ↔ germSpan U ≤ germSpan V :=
  MixedCompanionGermFields.Infinite.valueField_le_iff (canonical S)
    (canonical_independent h) U V hU hV

theorem field_equality_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace S)
    (hV : ∀ i,(V i : SequenceGerm) ∈ jointSpace S) :
    valueField U = valueField V ↔ germSpan U = germSpan V :=
  MixedCompanionGermFields.Infinite.valueField_eq_iff (canonical S)
    (canonical_independent h) U V hU hV

theorem relative_degree {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i,(U i : SequenceGerm) ∈ jointSpace S)
    (hV : ∀ i,(V i : SequenceGerm) ∈ jointSpace S)
    (hle : germSpan U ≤ germSpan V) :
    Algebra.trdeg (valueField U)
      (IntermediateField.extendScalars (valueField_le_of_germSpan_le U V hle)) =
      ↑(germRank V-germRank U) :=
  MixedCompanionGermFields.Infinite.relative_trdeg (canonical S)
    (canonical_independent h) U V hU hV hle

end
end BinomialPowerSums.SignedFreedom.Germs
