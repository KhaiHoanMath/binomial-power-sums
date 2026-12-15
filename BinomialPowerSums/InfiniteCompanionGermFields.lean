import BinomialPowerSums.MixedCompanionGermFields

/-!
# Finite value fields in an arbitrary independent rational germ span

The canonical spanning family need not be finite. Every finite family of
representative germs uses a finite canonical subfamily, so algebraic
independence, rationality, membership, and exact relative degree reduce
to the proved finite theorems. Representatives may mix arbitrary members
of the canonical pool and may be dependent or zero.
-/

namespace BinomialPowerSums.MixedCompanionGermFields.Infinite

open CompanionJets RationalGermDerivativeFields Set
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

local instance valueFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

private theorem finite_spanning_subfamily
    {R M ι κ : Type*} [Semiring R] [AddCommMonoid M] [_root_.Module R M] [Fintype ι]
    (C : κ → M) (U : ι → M)
    (hU : ∀ i, U i ∈ Submodule.span R (range C)) :
    ∃ t : Finset κ, ∀ i, U i ∈ Submodule.span R (range (fun k : t => C k.val)) := by
  classical
  have h : ((Finset.univ.image U : Finset M) : Set M) ⊆ Submodule.span R (range C) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hU i
  obtain ⟨T,hTC,hUT⟩ := Submodule.subset_span_finite_of_subset_span h
  choose e he using fun x : T => hTC x.property
  let t : Finset κ := Finset.univ.image e
  refine ⟨t,fun i => Submodule.span_mono ?_ (hUT ?_)⟩
  · intro x hx
    refine ⟨⟨e ⟨x,hx⟩,Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩⟩,he _⟩
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

/-- All members of a finite representative family have one common
finite canonical support. No finiteness assumption is made on the pool. -/
theorem finite_canonical_support {ι κ : Type*} [Fintype ι]
    (C : κ → ℕ → ℚ) (U : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ germSpan C) :
    ∃ t : Finset κ, ∀ i, (U i : SequenceGerm) ∈ germSpan (fun k : t => C k.val) :=
  finite_spanning_subfamily (fun k => (C k : SequenceGerm))
    (fun i => (U i : SequenceGerm)) hU

/-- Linear independence of the eventual rational germs is the exact
algebraic-independence criterion in an arbitrarily large canonical pool. -/
theorem series_independent_iff {ι κ : Type*} [Fintype ι]
    (C : κ → ℕ → ℚ) (hC : AlgebraicIndependent K (fun k => series (C k)))
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ germSpan C) :
    AlgebraicIndependent K (fun i => series (U i)) ↔
      LinearIndependent ℚ (fun i => (U i : SequenceGerm)) := by
  obtain ⟨t,ht⟩ := finite_canonical_support C U hU
  exact MixedCompanionGermFields.series_independent_iff (fun k : t => C k.val)
    (hC.comp Subtype.val Subtype.val_injective) U ht

theorem family_coordinates {ι κ : Type*} [Fintype ι]
    (C : κ → ℕ → ℚ) (hC : AlgebraicIndependent K (fun k => series (C k)))
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ germSpan C) :
    QuarticRepresentativeDerivativeFields.HasCoordinates (valueField U) (germRank U) := by
  obtain ⟨t,ht⟩ := finite_canonical_support C U hU
  exact MixedCompanionGermFields.family_coordinates (fun k : t => C k.val)
    (hC.comp Subtype.val Subtype.val_injective) U ht

theorem family_trdeg {ι κ : Type*} [Fintype ι]
    (C : κ → ℕ → ℚ) (hC : AlgebraicIndependent K (fun k => series (C k)))
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ germSpan C) :
    Algebra.trdeg K (valueField U) = germRank U :=
  (family_coordinates C hC U hU).trdeg

local instance valueFractionAlgebra (n : ℕ) :
    Algebra K (FractionRing (MvPolynomial (Fin n) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin n) K)

theorem family_rational {ι κ : Type*} [Fintype ι]
    (C : κ → ℕ → ℚ) (hC : AlgebraicIndependent K (fun k => series (C k)))
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ germSpan C) :
    Nonempty (FractionRing (MvPolynomial (Fin (germRank U)) K) ≃ₐ[K] valueField U) :=
  (family_coordinates C hC U hU).rational

theorem valueField_le_iff {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    (C : μ → ℕ → ℚ) (hC : AlgebraicIndependent K (fun k => series (C k)))
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ germSpan C)
    (hV : ∀ i, (V i : SequenceGerm) ∈ germSpan C) :
    valueField U ≤ valueField V ↔ germSpan U ≤ germSpan V := by
  let W : ι ⊕ κ → ℕ → ℚ := Sum.elim U V
  have hW : ∀ i, (W i : SequenceGerm) ∈ germSpan C := by
    rintro (i|i)
    · exact hU i
    · exact hV i
  obtain ⟨t,ht⟩ := finite_canonical_support C W hW
  exact MixedCompanionGermFields.valueField_le_iff (fun k : t => C k.val)
    (hC.comp Subtype.val Subtype.val_injective) U V
    (fun i => ht (Sum.inl i)) (fun i => ht (Sum.inr i))

theorem valueField_eq_iff {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    (C : μ → ℕ → ℚ) (hC : AlgebraicIndependent K (fun k => series (C k)))
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ germSpan C)
    (hV : ∀ i, (V i : SequenceGerm) ∈ germSpan C) :
    valueField U = valueField V ↔ germSpan U = germSpan V := by
  constructor
  · intro h
    exact le_antisymm ((valueField_le_iff C hC U V hU hV).mp h.le)
      ((valueField_le_iff C hC V U hV hU).mp h.ge)
  · exact valueField_eq_of_germSpan_eq U V

theorem series_mem_valueField_iff {ι κ : Type*} [Fintype ι]
    (C : κ → ℕ → ℚ) (hC : AlgebraicIndependent K (fun k => series (C k)))
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ germSpan C)
    (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ germSpan C) :
    series u ∈ valueField U ↔ (u : SequenceGerm) ∈ germSpan U := by
  let W : Option ι → ℕ → ℚ := fun i => i.elim u U
  have hW : ∀ i : Option ι, (W i : SequenceGerm) ∈ germSpan C := by
    rintro (_|i)
    · exact hu
    · exact hU i
  obtain ⟨t,ht⟩ := finite_canonical_support C W hW
  exact MixedCompanionGermFields.series_mem_valueField_iff (fun k : t => C k.val)
    (hC.comp Subtype.val Subtype.val_injective) U (fun i => ht (some i)) u (ht none)

/-- Successive value-field degrees depend only on the two finite germ
ranks, even when the surrounding canonical span is infinite. -/
theorem relative_trdeg {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    (C : μ → ℕ → ℚ) (hC : AlgebraicIndependent K (fun k => series (C k)))
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ germSpan C)
    (hV : ∀ i, (V i : SequenceGerm) ∈ germSpan C)
    (h : germSpan U ≤ germSpan V) :
    Algebra.trdeg (valueField U)
      (IntermediateField.extendScalars (valueField_le_of_germSpan_le U V h)) =
      ↑(germRank V-germRank U) :=
  QuarticRepresentativeDerivativeFields.relative_trdeg_of_restrictScalars
    (R := K) (A := L) (valueField U)
    (IntermediateField.extendScalars (valueField_le_of_germSpan_le U V h))
    (family_trdeg C hC U hU) (family_trdeg C hC V hV)

end
end BinomialPowerSums.MixedCompanionGermFields.Infinite
