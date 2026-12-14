import BinomialPowerSums.CubicRepresentativeDerivativeFields

/-!
# Rational derivative fields for three low-exponent recurrence families

Arbitrary finite rational ordinary cubic, ordinary quartic, and signed cubic
families have a joint rational derivative field. Its degree is twice the
cubic germ rank, plus the seed-sensitive quartic degree, plus two exactly
when the signed cubic germ span is nonzero. Every derivative is retained.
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
local notation "C" => Label.solutions (Label.ordinary 0)
local notation "V" => Label.solutions (Label.ordinary 1)
local notation "D" => Label.solutions (Label.alternating 0)

local instance threeFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

def collection {ι κ μ : Type*} (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) (Z : μ → ℕ → ℚ) :
    ι ⊕ (κ ⊕ μ) → ℕ → ℚ := Sum.elim U (Sum.elim W Z)

def degree {ι κ μ : Type*} (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) (Z : μ → ℕ → ℚ) : ℕ :=
  2*germRank U + mixedSpanDegree W Z

theorem quarticDixon_contains {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : ι → ℕ → ℚ) (Z : κ → ℕ → ℚ)
    (hW : ∀ i, (W i : SequenceGerm) ∈ V) (hZ : ∀ i, (Z i : SequenceGerm) ∈ D) :
    field (Sum.elim W Z) ≤ CubicRepresentativeDerivativeFields.quarticDixon := by
  change field (Sum.elim W Z) ≤ singleField dixon ⊔ field canonical
  rw [field_sum,canonical_field]
  apply sup_le
  · exact (family_field_le_full W hW).trans le_sup_right
  · apply le_trans ?_ le_sup_left
    apply field_le_of_germSpan_le
    rw [singleton_span,← dixon_solution_space]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hZ i)

/-- Joint rational coordinates for arbitrary finite families from the
three actual recurrence spaces, including arbitrary rational prefixes. -/
theorem family_coordinates {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) (Z : μ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ C)
    (hW : ∀ i, (W i : SequenceGerm) ∈ V) (hZ : ∀ i, (Z i : SequenceGerm) ∈ D) :
    HasCoordinates (field (collection U W Z)) (degree U W Z) := by
  obtain ⟨x,hx,hxgen⟩ := CubicRepresentativeDerivativeFields.family_coordinates_over U hU
  obtain ⟨y,hy,hygen⟩ := mixed_family_coordinates W Z hW hZ
  have hm (i : Fin (mixedSpanDegree W Z)) :
      y i ∈ CubicRepresentativeDerivativeFields.quarticDixon := by
    apply quarticDixon_contains W Z hW hZ
    rw [← hygen]
    exact IntermediateField.subset_adjoin K _ (mem_range_self i)
  have hi : AlgebraicIndependent K (Sum.elim x y) :=
    hy.sumElim_of_tower (S := CubicRepresentativeDerivativeFields.quarticDixon)
      (by rintro _ ⟨i,rfl⟩; exact ⟨⟨_,hm i⟩,rfl⟩) hx
  have hg : IntermediateField.adjoin K (range (Sum.elim x y)) =
      field (collection U W Z) := by
    rw [Set.Sum.elim_range,IntermediateField.adjoin_union,hxgen,hygen,collection,field_sum]
  have h := coordinates_of_tuple _ hi
  rw [hg] at h
  simpa only [Fintype.card_sum,Fintype.card_fin,degree,mixedSpanDegree] using h

theorem family_trdeg {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) (Z : μ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ C)
    (hW : ∀ i, (W i : SequenceGerm) ∈ V) (hZ : ∀ i, (Z i : SequenceGerm) ∈ D) :
    Algebra.trdeg K (field (collection U W Z)) = degree U W Z :=
  (family_coordinates U W Z hU hW hZ).trdeg

theorem degree_eq_rank_formula {ι κ μ : Type*} [Fintype κ]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) (Z : μ → ℕ → ℚ)
    (hW : ∀ i, (W i : SequenceGerm) ∈ V) :
    degree U W Z = 2*germRank U +
      (3*germRank W - if (seed : SequenceGerm) ∈ germSpan W then 1 else 0) +
      if germSpan Z = ⊥ then 0 else 2 := by
  rw [degree,mixedSpanDegree,spanDegree_eq_rank_formula W hW,Nat.add_assoc]

local instance threeFractionAlgebra (n : ℕ) :
    Algebra K (FractionRing (MvPolynomial (Fin n) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin n) K)

theorem family_rational {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) (Z : μ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ C)
    (hW : ∀ i, (W i : SequenceGerm) ∈ V) (hZ : ∀ i, (Z i : SequenceGerm) ∈ D) :
    Nonempty (FractionRing (MvPolynomial (Fin (degree U W Z)) K) ≃ₐ[K]
      field (collection U W Z)) :=
  (family_coordinates U W Z hU hW hZ).rational

theorem field_mono {ι κ μ ι' κ' μ' : Type*} [Fintype ι'] [Fintype κ'] [Fintype μ']
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) (Z : μ → ℕ → ℚ)
    (U' : ι' → ℕ → ℚ) (W' : κ' → ℕ → ℚ) (Z' : μ' → ℕ → ℚ)
    (hU : germSpan U ≤ germSpan U') (hW : germSpan W ≤ germSpan W')
    (hZ : germSpan Z ≤ germSpan Z') :
    field (collection U W Z) ≤ field (collection U' W' Z') := by
  simp only [collection,field_sum]
  exact sup_le_sup (field_le_of_germSpan_le U U' hU)
    (sup_le_sup (field_le_of_germSpan_le W W' hW) (field_le_of_germSpan_le Z Z' hZ))

/-- Relative degrees between arbitrary nested finite collections are
the differences of the exact rank-and-seed-incidence degree formula. -/
theorem relative_trdeg {ι κ μ ι' κ' μ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype μ']
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ) (Z : μ → ℕ → ℚ)
    (U' : ι' → ℕ → ℚ) (W' : κ' → ℕ → ℚ) (Z' : μ' → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ C) (hW : ∀ i, (W i : SequenceGerm) ∈ V)
    (hZ : ∀ i, (Z i : SequenceGerm) ∈ D)
    (hU' : ∀ i, (U' i : SequenceGerm) ∈ C) (hW' : ∀ i, (W' i : SequenceGerm) ∈ V)
    (hZ' : ∀ i, (Z' i : SequenceGerm) ∈ D)
    (hUU : germSpan U ≤ germSpan U') (hWW : germSpan W ≤ germSpan W')
    (hZZ : germSpan Z ≤ germSpan Z') :
    Algebra.trdeg (field (collection U W Z))
      (IntermediateField.extendScalars (field_mono U W Z U' W' Z' hUU hWW hZZ)) =
      ↑(degree U' W' Z' - degree U W Z) := by
  exact relative_trdeg_of_restrictScalars (R := K) (A := L) (field (collection U W Z))
    (IntermediateField.extendScalars (field_mono U W Z U' W' Z' hUU hWW hZZ))
    (family_trdeg U W Z hU hW hZ) (family_trdeg U' W' Z' hU' hW' hZ')

end
end BinomialPowerSums.ThreeFamilyDerivativeFields
