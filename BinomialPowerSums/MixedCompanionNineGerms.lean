import BinomialPowerSums.MixedCompanionGermFields
import BinomialPowerSums.MixedNineSpaces

/-!
# Arbitrary mixed germs in nine complete prescribed solution spaces

The complete ordinary cubic and quartic spaces, two prescribed distinct
ordinary exponents at least five, the alternating cubic, quartic and
quintic spaces, and two prescribed distinct alternating exponents at least
six form one joint rational germ space. Every finite family in this joint
space is allowed: its members may mix the nine labels, be dependent or
zero, and have arbitrary finite initial segments.

For this joint space, rational germ rank is exactly the transcendence
degree of the field of generating-series values. Algebraic independence
is equivalent to rational linear independence of germs; every resulting
value field is rational. Relative degrees are rank differences.
-/

namespace BinomialPowerSums.MixedCompanionNineGerms

open CompanionJets RationalGermDerivativeFields MixedCompanionGermFields Set
open Coincident.MixedNineSpaces
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 3000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

local instance mixedValueFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

/-- All canonical companions, including every intermediate index, in
the nine prescribed spaces. -/
def canonical (s t u v : ℕ) :
    (Σ k : Fin 9, Fin (labels s t u v k).width) → ℕ → ℚ :=
  fun i => (labels s t u v i.1).companion i.2

/-- The joint rational span permits arbitrary combinations across
different labels and signs. -/
def jointSpace (s t u v : ℕ) : Submodule ℚ SequenceGerm :=
  germSpan (canonical s t u v)

theorem label_solutions_le_jointSpace (s t u v : ℕ) (k : Fin 9) :
    (labels s t u v k).solutions ≤ jointSpace s t u v := by
  rw [← label_germSpan]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span (mem_range_self (⟨k,i⟩ :
    Σ k : Fin 9, Fin (labels s t u v k).width))

/-- The joint span is exactly the sum of the nine actual rational
solution spaces, without choosing a basis separately in each summand. -/
theorem jointSpace_eq_iSup (s t u v : ℕ) :
    jointSpace s t u v = ⨆ k : Fin 9, (labels s t u v k).solutions := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (le_iSup (fun k : Fin 9 => (labels s t u v k).solutions) i.1)
      ((labels s t u v i.1).companion_mem i.2)
  · exact iSup_le (label_solutions_le_jointSpace s t u v)

theorem canonical_independent {s t u v : ℕ} (hst : s < t) (huv : u < v) :
    AlgebraicIndependent K (fun i => series (canonical s t u v i)) :=
  labels_independent hst huv

theorem canonical_germs_independent {s t u v : ℕ} (hst : s < t) (huv : u < v) :
    LinearIndependent ℚ (fun i => (canonical s t u v i : SequenceGerm)) :=
  germ_independent_of_series_independent _ (canonical_independent hst huv)

/-- No prescribed basis or assignment of a representative to one label
is required. This is an exact criterion, also for dependent families. -/
theorem algebraicIndependent_iff {ι : Type*} [Fintype ι] {s t u v : ℕ}
    (hst : s < t) (huv : u < v) (U : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ jointSpace s t u v) :
    AlgebraicIndependent K (fun i => series (U i)) ↔
      LinearIndependent ℚ (fun i => (U i : SequenceGerm)) :=
  series_independent_iff (canonical s t u v) (canonical_independent hst huv) U hU

theorem coordinates {ι : Type*} [Fintype ι] {s t u v : ℕ}
    (hst : s < t) (huv : u < v) (U : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ jointSpace s t u v) :
    QuarticRepresentativeDerivativeFields.HasCoordinates (valueField U) (germRank U) :=
  family_coordinates (canonical s t u v) (canonical_independent hst huv) U hU

/-- The degree of an arbitrary mixed finite family is its rational
germ rank, including all rank-deficient and zero cases. -/
theorem trdeg {ι : Type*} [Fintype ι] {s t u v : ℕ}
    (hst : s < t) (huv : u < v) (U : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ jointSpace s t u v) :
    Algebra.trdeg K (valueField U) = germRank U :=
  family_trdeg (canonical s t u v) (canonical_independent hst huv) U hU

local instance mixedValueFractionAlgebra (n : ℕ) :
    Algebra K (FractionRing (MvPolynomial (Fin n) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin n) K)

/-- The full field is rational; no unrecorded algebraic extension
remains after choosing a rational germ basis. -/
theorem rational {ι : Type*} [Fintype ι] {s t u v : ℕ}
    (hst : s < t) (huv : u < v) (U : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ jointSpace s t u v) :
    Nonempty (FractionRing (MvPolynomial (Fin (germRank U)) K) ≃ₐ[K] valueField U) :=
  family_rational (canonical s t u v) (canonical_independent hst huv) U hU

/-- Rational expressions in the representative series do not produce
any new direction of the joint rational germ space. -/
theorem membership_iff {ι : Type*} [Fintype ι] {s t u v : ℕ}
    (hst : s < t) (huv : u < v) (U : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ jointSpace s t u v)
    (a : ℕ → ℚ) (ha : (a : SequenceGerm) ∈ jointSpace s t u v) :
    series a ∈ valueField U ↔ (a : SequenceGerm) ∈ germSpan U :=
  series_mem_valueField_iff (canonical s t u v)
    (canonical_independent hst huv) U hU a ha

theorem field_inclusion_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {s t u v : ℕ}
    (hst : s < t) (huv : u < v) (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ jointSpace s t u v)
    (hV : ∀ i, (V i : SequenceGerm) ∈ jointSpace s t u v) :
    valueField U ≤ valueField V ↔ germSpan U ≤ germSpan V :=
  valueField_le_iff (canonical s t u v) (canonical_independent hst huv) U V hU hV

theorem field_equality_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {s t u v : ℕ}
    (hst : s < t) (huv : u < v) (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ jointSpace s t u v)
    (hV : ∀ i, (V i : SequenceGerm) ∈ jointSpace s t u v) :
    valueField U = valueField V ↔ germSpan U = germSpan V :=
  valueField_eq_iff (canonical s t u v) (canonical_independent hst huv) U V hU hV

/-- Every nested pair of finite mixed germ spans gives the expected
exact successive transcendence degree of its actual value fields. -/
theorem relative_degree {ι κ : Type*} [Fintype ι] [Fintype κ] {s t u v : ℕ}
    (hst : s < t) (huv : u < v) (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ jointSpace s t u v)
    (hV : ∀ i, (V i : SequenceGerm) ∈ jointSpace s t u v)
    (h : germSpan U ≤ germSpan V) :
    Algebra.trdeg (valueField U)
      (IntermediateField.extendScalars (valueField_le_of_germSpan_le U V h)) =
      ↑(germRank V-germRank U) :=
  MixedCompanionGermFields.relative_trdeg (canonical s t u v)
    (canonical_independent hst huv) U V hU hV h

/-- The joint space dimension counts every canonical intermediate
companion at the nine prescribed labels. -/
theorem jointSpace_finrank {s t u v : ℕ} (hst : s < t) (huv : u < v) :
    _root_.Module.finrank ℚ (jointSpace s t u v) =
      Fintype.card (Σ k : Fin 9, Fin (labels s t u v k).width) :=
  finrank_span_eq_card (canonical_germs_independent hst huv)

/-- In particular, the nine spaces through ordinary exponent six and
alternating exponent seven form a 21-dimensional rational germ space. -/
theorem low_jointSpace_finrank : _root_.Module.finrank ℚ (jointSpace 0 1 0 1) = 21 :=
  (jointSpace_finrank (by decide : 0 < 1) (by decide : 0 < 1)).trans
    through_six_and_signed_seven_card

theorem complete_valueField_trdeg {s t u v : ℕ} (hst : s < t) (huv : u < v) :
    Algebra.trdeg K (valueField (canonical s t u v)) =
      Fintype.card (Σ k : Fin 9, Fin (labels s t u v k).width) := by
  rw [trdeg hst huv (canonical s t u v) (fun i =>
    Submodule.subset_span (mem_range_self i))]
  exact congrArg (fun n : ℕ => (n : Cardinal)) (jointSpace_finrank hst huv)

theorem low_complete_valueField_trdeg :
    Algebra.trdeg K (valueField (canonical 0 1 0 1)) = 21 := by
  rw [complete_valueField_trdeg (by decide : 0 < 1) (by decide : 0 < 1),
    through_six_and_signed_seven_card]
  norm_num

end
end BinomialPowerSums.MixedCompanionNineGerms
