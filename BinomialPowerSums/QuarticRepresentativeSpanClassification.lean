import BinomialPowerSums.QuarticRepresentativeDerivativeFields
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-!
# Exact quartic derivative fields for every finite rational germ family

The degree is zero, two, three, or five according as the rational span is
zero, the seed line, another line, or the complete quartic space. Each
field is rational. Subtracting these degrees gives exact relative
transcendence degrees for all inclusions of finite rational germ spans.
-/

namespace BinomialPowerSums.QuarticRepresentativeDerivativeFields

open CompanionJets Companions AperySpace Filter Set RationalGermDerivativeFields
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 3000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "V" => Label.solutions (Label.ordinary 1)

local instance classificationFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

local instance classificationSeedLineFinite : FiniteDimensional ℚ seedLine :=
  FiniteDimensional.span_singleton ℚ (seed : SequenceGerm)

local instance classificationSolutionFinite : FiniteDimensional ℚ V :=
  FiniteDimensional.of_finrank_pos (by rw [solutions_finrank]; decide)

/-- Rational coordinates in the original Laurent-series field. -/
def HasCoordinates (E : IntermediateField K L) (n : ℕ) : Prop :=
  ∃ x : Fin n → L, AlgebraicIndependent K x ∧
    IntermediateField.adjoin K (range x) = E

theorem coordinates_of_tuple {ι : Type} [Fintype ι] (x : ι → L)
    (hx : AlgebraicIndependent K x) :
    HasCoordinates (IntermediateField.adjoin K (range x)) (Fintype.card ι) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨x ∘ e,hx.comp e e.injective,?_⟩
  rw [range_comp,e.surjective.range_eq,image_univ]

theorem HasCoordinates.trdeg {E : IntermediateField K L} {n : ℕ}
    (h : HasCoordinates E n) : Algebra.trdeg K E = n := by
  obtain ⟨x,hx,rfl⟩ := h
  simpa only [Fintype.card_fin] using independent_adjoin_trdeg x hx

local instance fractionAlgebra (n : ℕ) : Algebra K (FractionRing (MvPolynomial (Fin n) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin n) K)

/-- The coordinates identify the whole derivative field with a rational
function field, without any residual algebraic extension. -/
theorem HasCoordinates.rational {E : IntermediateField K L} {n : ℕ}
    (h : HasCoordinates E n) :
    Nonempty (FractionRing (MvPolynomial (Fin n) K) ≃ₐ[K] E) := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨hx.aevalEquivField.trans (IntermediateField.equivOfEq he)⟩

theorem seedLine_coordinates : HasCoordinates (singleField seed) 2 :=
  ⟨_,QuarticJet.seed_independent,seedField_two_generated⟩

theorem nonseed_coordinates (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ V)
    (hs : (u : SequenceGerm) ∉ seedLine) : HasCoordinates (singleField u) 3 :=
  ⟨_,nonseed_three_independent u hu hs,
    singleField_three_generated u hu (fun hz => hs (hz ▸ seedLine.zero_mem))⟩

theorem secondary_not_seedLine : (canonical 1 : SequenceGerm) ∉ seedLine := by
  intro hs
  have he : V ≤ seedLine := by
    rw [← canonical_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Submodule.subset_span (Set.mem_singleton _)
    · exact hs
  have hh := Submodule.finrank_mono he
  rw [solutions_finrank,seedLine_finrank] at hh
  omega

theorem full_coordinates : HasCoordinates (jetField QuarticJet.labels) 5 := by
  have hi := adaptedTuple_independent (canonical 1)
    ((Label.ordinary 1).companion_mem (⟨1,by decide⟩)) secondary_not_seedLine
  have h := coordinates_of_tuple (adaptedTuple (canonical 1)) hi
  rw [adaptedTuple_generates (canonical 1)
    ((Label.ordinary 1).companion_mem (⟨1,by decide⟩)) secondary_not_seedLine] at h
  simpa only [Fintype.card_sum,Fintype.card_fin,Nat.reduceAdd] using h

/-- This degree records the seed-line incidence as well as the rational
dimension; two distinct kinds of one-dimensional span must be distinguished. -/
def spanDegree {ι : Type*} (U : ι → ℕ → ℚ) : ℕ := by
  classical
  exact if germSpan U = ⊥ then 0 else
    if germSpan U = seedLine then 2 else
    if germSpan U = V then 5 else 3

theorem proper_nonzero_span_is_line {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V)
    (hb : germSpan U ≠ ⊥) (hf : germSpan U ≠ V) :
    ∃ u : ℕ → ℚ, (u : SequenceGerm) ∈ V ∧ (u : SequenceGerm) ≠ 0 ∧
      germSpan U = germSpan (fun _ : Fin 1 => u) := by
  let W := germSpan U
  let : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (finite_range _)
  have hle : W ≤ V := family_span_le U hU
  have hm : _root_.Module.finrank ℚ W ≤ 2 :=
    (Submodule.finrank_mono hle).trans_eq solutions_finrank
  have hz : _root_.Module.finrank ℚ W ≠ 0 :=
    fun h => hb (Submodule.finrank_eq_zero.mp h)
  have ht : _root_.Module.finrank ℚ W ≠ 2 := by
    intro h
    exact hf (Submodule.eq_of_le_of_finrank_eq hle (h.trans solutions_finrank.symm))
  have hd : _root_.Module.finrank ℚ W = 1 := by omega
  obtain ⟨x,hx,hn⟩ := W.ne_bot_iff.mp hb
  induction x using Germ.inductionOn with
  | _ u =>
    refine ⟨u,hle hx,hn,?_⟩
    rw [singleton_span]
    exact eq_span_singleton_of_mem_of_finrank_eq_one hd hx hn

theorem field_eq_bot_of_span_eq_bot {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hb : germSpan U = ⊥) : field U = ⊥ := by
  let Z : Fin 0 → ℕ → ℚ := Fin.elim0
  have hZ : germSpan Z = ⊥ := by simp [germSpan,Z]
  have he := field_eq_of_germSpan_eq U Z (hb.trans hZ.symm)
  have hr : range (fun p : Fin 0 × ℕ => jet (Z p.1) p.2) = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro _ ⟨⟨i,_⟩,_⟩
    exact Fin.elim0 i
  have hz : field Z = ⊥ := by
    rw [field,hr,IntermediateField.adjoin_empty]
  exact he.trans hz

/-- Every finite rational quartic family has a rational complete derivative
field, with the exact number of coordinates dictated by its germ span. -/
theorem family_coordinates {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V) :
    HasCoordinates (field U) (spanDegree U) := by
  classical
  by_cases hb : germSpan U = ⊥
  · rw [spanDegree,if_pos hb,field_eq_bot_of_span_eq_bot U hb]
    refine ⟨Fin.elim0,algebraicIndependent_empty_type_iff.mpr (algebraMap K L).injective,?_⟩
    simp
  by_cases hs : germSpan U = seedLine
  · rw [spanDegree,if_neg hb,if_pos hs]
    have he : field U = singleField seed := by
      apply field_eq_of_germSpan_eq
      rw [hs,singleton_span]
      rfl
    rw [he]
    exact seedLine_coordinates
  by_cases hf : germSpan U = V
  · rw [spanDegree,if_neg hb,if_neg hs,if_pos hf]
    have he : field U = jetField QuarticJet.labels :=
      (field_eq_of_germSpan_eq U canonical (hf.trans canonical_span.symm)).trans canonical_field
    rw [he]
    exact full_coordinates
  · rw [spanDegree,if_neg hb,if_neg hs,if_neg hf]
    obtain ⟨u,hu,hn,he⟩ := proper_nonzero_span_is_line U hU hb hf
    have huS : (u : SequenceGerm) ∉ seedLine := by
      intro h
      exact hs (he.trans (seedLine_eq_singleton u h hn))
    rw [field_eq_of_germSpan_eq U (fun _ : Fin 1 => u) he]
    exact nonseed_coordinates u hu huS

/-- The four exact cases for a finite rational quartic derivative field. -/
theorem family_trdeg {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V) :
    Algebra.trdeg K (field U) = spanDegree U :=
  (family_coordinates U hU).trdeg

theorem family_rational {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V) :
    Nonempty (FractionRing (MvPolynomial (Fin (spanDegree U)) K) ≃ₐ[K] field U) :=
  (family_coordinates U hU).rational

/-- The same answer as a rank formula: each germ dimension contributes
three, with one correction exactly when the span contains the seed. -/
theorem spanDegree_eq_rank_formula {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V) :
    spanDegree U = 3*germRank U - if (seed : SequenceGerm) ∈ germSpan U then 1 else 0 := by
  classical
  by_cases hb : germSpan U = ⊥
  · rw [spanDegree,if_pos hb,germRank,hb]
    simp [seed_ne_zero]
  by_cases hs : germSpan U = seedLine
  · have hm : (seed : SequenceGerm) ∈ seedLine :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [spanDegree,if_neg hb,if_pos hs,germRank,hs,seedLine_finrank,if_pos hm]
    rfl
  by_cases hf : germSpan U = V
  · rw [spanDegree,if_neg hb,if_neg hs,if_pos hf,germRank,hf,solutions_finrank,
      if_pos seed_mem_solutions]
    rfl
  · obtain ⟨u,_,hn,he⟩ := proper_nonzero_span_is_line U hU hb hf
    have hd : germRank U = 1 := by
      rw [germRank,he,singleton_span]
      exact finrank_span_singleton hn
    have hm : (seed : SequenceGerm) ∉ germSpan U := by
      intro h
      apply hs
      exact eq_span_singleton_of_mem_of_finrank_eq_one hd h seed_ne_zero
    rw [spanDegree,if_neg hb,if_neg hs,if_neg hf,hd,if_neg hm]
    rfl

theorem family_trdeg_rank_formula {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ V) :
    Algebra.trdeg K (field U) =
      ↑(3*germRank U - if (seed : SequenceGerm) ∈ germSpan U then 1 else 0) := by
  rw [family_trdeg U hU,spanDegree_eq_rank_formula U hU]

theorem finite_tower_trdeg {R A B : Type} [Field R] [Field A] [Field B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    {m n : ℕ} (hA : Algebra.trdeg R A = m) (hB : Algebra.trdeg R B = n) :
    Algebra.trdeg A B = ↑(n-m) := by
  let : FaithfulSMul R A :=
    (faithfulSMul_iff_algebraMap_injective R A).mpr (algebraMap R A).injective
  let : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (algebraMap A B).injective
  have ht := trdeg_add_eq R A (A := B)
  rw [hA,hB] at ht
  have hsum : (m : Cardinal) + Algebra.trdeg A B < Cardinal.aleph0 := by
    rw [ht]
    exact Cardinal.natCast_lt_aleph0
  have hfin : Algebra.trdeg A B < Cardinal.aleph0 :=
    (le_add_of_nonneg_left (show (0 : Cardinal) ≤ m from zero_le)).trans_lt hsum
  have he := Cardinal.cast_toNat_of_lt_aleph0 hfin
  have hn : m + (Algebra.trdeg A B).toNat = n := by
    exact_mod_cast (show (m : Cardinal) + ↑(Algebra.trdeg A B).toNat = n by rw [he]; exact ht)
  rw [← he]
  congr 1
  omega

/-- A scalar-explicit form of the finite tower formula for an actual
intermediate field. The absolute degree is taken after restricting scalars. -/
theorem relative_trdeg_of_restrictScalars {R A : Type} [Field R] [Field A] [Algebra R A]
    (E : IntermediateField R A) (T : IntermediateField E A) {m n : ℕ}
    (hE : Algebra.trdeg R E = m) (hT : Algebra.trdeg R (T.restrictScalars R) = n) :
    Algebra.trdeg E T = ↑(n-m) := by
  let : Algebra E T := T.toSubalgebra.algebra
  let : Algebra R T := (T.restrictScalars R).toSubalgebra.algebra
  let : IsScalarTower R E T :=
    .of_algebraMap_eq (R := R) (S := E) (A := T) (fun _ => rfl)
  exact finite_tower_trdeg (R := R) (A := E) (B := T) hE hT

/-- Relative transcendence degree between any two nested finite quartic
germ spans. This includes dependent adjunctions and both kinds of lines. -/
theorem relative_trdeg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (W : κ → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ V) (hW : ∀ i, (W i : SequenceGerm) ∈ V)
    (h : germSpan U ≤ germSpan W) :
    Algebra.trdeg (field U)
      (IntermediateField.extendScalars (field_le_of_germSpan_le U W h)) =
      ↑(spanDegree W-spanDegree U) := by
  exact relative_trdeg_of_restrictScalars (R := K) (A := L) (field U)
    (IntermediateField.extendScalars (field_le_of_germSpan_le U W h))
    (family_trdeg U hU) (family_trdeg W hW)

end
end BinomialPowerSums.QuarticRepresentativeDerivativeFields
