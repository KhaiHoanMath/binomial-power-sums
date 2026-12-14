import BinomialPowerSums.CubicQuarticDixonDerivativeBase
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Complete derivative fields of arbitrary rational ordinary cubic families

Every independent rational solution germ contributes two initial derivative
coordinates. They remain independent over the entire quartic--Dixon field.
Passing to a basis of an arbitrary finite germ span gives rational fields of
degree twice the rank, including dependent and finitely supported families.
-/

namespace BinomialPowerSums.CubicRepresentativeDerivativeFields

open CompanionJets Companions AperySpace Filter Set RationalGermDerivativeFields
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 3000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "C" => Label.solutions (Label.ordinary 0)

local instance cubicFieldAlgebra (E : IntermediateField K L) : Algebra K E :=
  E.toSubalgebra.algebra

theorem solutions_finrank : _root_.Module.finrank ℚ C = 2 := by
  have hp : _root_.Module.finrank ℚ (periodSpace 2) = 2 := by
    rw [periodSpace,finrank_span_eq_card
      (evenPowers_linearIndependent Real.transcendental_pi 2)]
    simp
  exact (ordinaryLimitEquiv 2 2).finrank_eq.trans hp

local instance cubicSolutionFinite : FiniteDimensional ℚ C :=
  FiniteDimensional.of_finrank_pos (by rw [solutions_finrank]; decide)

theorem canonical_span : germSpan canonical = C := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (Label.ordinary 0).companion_mem i
  · rintro x ⟨c,rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
    refine ⟨c,?_⟩
    change (∑ i : Fin 2, (Germ.coeAddHom (atTop : Filter ℕ)) (c i • canonical i)) = _
    rw [← map_sum]
    apply congrArg (fun u : ℕ → ℚ => (u : SequenceGerm))
    ext n
    simp [canonical,smul_eq_mul]

theorem extend_to_basis {ι : Type*} (x : ι → C) (hx : LinearIndependent ℚ x) :
    ∃ (B : _root_.Module.Basis (Fin 2) ℚ C) (e : ι → Fin 2),
      Function.Injective e ∧ ∀ i, B (e i) = x i := by
  classical
  let hs := hx.linearIndepOn_id
  let J := hs.extend (Set.subset_univ _)
  let B : _root_.Module.Basis J ℚ C := _root_.Module.Basis.extend hs
  let : Finite J := _root_.Module.Finite.finite_basis B
  let : Fintype J := Fintype.ofFinite J
  have hc : Fintype.card J = 2 :=
    (_root_.Module.finrank_eq_card_basis B).symm.trans solutions_finrank
  let q : J ≃ Fin 2 := Fintype.equivFinOfCardEq hc
  let j (i : ι) : J := ⟨x i,hs.subset_extend (Set.subset_univ _) (Set.mem_range_self i)⟩
  refine ⟨B.reindex q,fun i => q (j i),?_,?_⟩
  · intro i k hik
    exact hx.injective (congrArg Subtype.val (q.injective hik))
  · intro i
    simp only [_root_.Module.Basis.reindex_apply,Equiv.symm_apply_apply]
    exact _root_.Module.Basis.extend_apply_self hs (j i)

/-- The first two jets of every independent rational cubic family are
independent even after adjoining all quartic and Dixon derivatives. -/
theorem initial_jets_independent_over {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ C)
    (hi : LinearIndependent ℚ (fun i => (U i : SequenceGerm))) :
    AlgebraicIndependent quarticDixon (fun p : ι × Fin 2 => jet (U p.1) p.2.val) := by
  let x (i : ι) : C := ⟨(U i : SequenceGerm),hU i⟩
  have hx : LinearIndependent ℚ x := LinearIndependent.of_comp (Label.solutions (Label.ordinary 0)).subtype hi
  obtain ⟨B,e,he,hB⟩ := extend_to_basis x hx
  have rep (i : Fin 2) : ∃ u : ℕ → ℚ, (u : SequenceGerm) = (B i).val := by
    induction (B i).val using Germ.inductionOn with
    | _ u => exact ⟨u,rfl⟩
  choose V hV using rep
  have hspan : germSpan V = C := by
    change Submodule.span ℚ (range fun i => (V i : SequenceGerm)) = C
    simp only [hV]
    change Submodule.span ℚ (range ((Label.solutions (Label.ordinary 0)).subtype ∘ B)) = C
    rw [range_comp,← Submodule.map_span,B.span_eq,Submodule.map_top,
      Submodule.range_subtype]
  have hfull := jets_independent_over_of_germ_span quarticDixon canonical V 2
    canonical_independent_over (fun i => by
      rw [hspan]
      exact (Label.ordinary 0).companion_mem i)
  have heprod : Function.Injective (fun p : ι × Fin 2 => (e p.1,p.2)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    exact Prod.ext (he (congrArg (fun q : Fin 2 × Fin 2 => q.1) h))
      (congrArg (fun q : Fin 2 × Fin 2 => q.2) h)
  have hv := hfull.comp (fun p : ι × Fin 2 => (e p.1,p.2)) heprod
  apply jets_independent_over_of_germ_span quarticDixon (fun i => V (e i)) U 2 hv
  intro i
  have hg : (V (e i) : SequenceGerm) = (U i : SequenceGerm) :=
    (hV (e i)).trans (congrArg Subtype.val (hB i))
  rw [hg]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- Restrict independence through an intermediate field without exposing
the concrete Laurent-series scalar maps during specialization. -/
theorem independent_restrict_intermediate {R A ι : Type*}
    [Field R] [Field A] [Algebra R A]
    (B : IntermediateField R A) (x : ι → A)
    (h : AlgebraicIndependent B x) : AlgebraicIndependent R x := by
  let : Algebra R B := B.toSubalgebra.algebra
  let : IsScalarTower R B A :=
    .of_algebraMap_eq (R := R) (S := B) (A := A) (fun _ => rfl)
  exact h.restrictScalars (algebraMap R B).injective

theorem initial_jets_independent {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ C)
    (hi : LinearIndependent ℚ (fun i => (U i : SequenceGerm))) :
    AlgebraicIndependent K (fun p : ι × Fin 2 => jet (U p.1) p.2.val) :=
  independent_restrict_intermediate (R := K) (A := L) quarticDixon _
    (initial_jets_independent_over U hU hi)

theorem jet_mem_two (u : ℕ → ℚ) (hu : (u : SequenceGerm) ∈ C)
    (hn : (u : SequenceGerm) ≠ 0) (k : ℕ) :
    jet u k ∈ IntermediateField.adjoin K (range fun i : Fin 2 => jet u i.val) := by
  obtain ⟨m,hm,A,hA,h⟩ := common_jet_equation (Label.ordinary 0)
  obtain ⟨b,hb⟩ := h u hu (fun hz => hn (Germ.coe_eq.mpr hz))
  apply IntermediateField.adjoin.mono K _ _ ?_
    (jet_mem_of_equation u A (hA.trans_ne one_ne_zero) b hb k)
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val,i.isLt.trans_le hm⟩,rfl⟩

theorem initial_jets_generate {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ C)
    (hi : LinearIndependent ℚ (fun i => (U i : SequenceGerm))) :
    IntermediateField.adjoin K
      (range fun p : ι × Fin 2 => jet (U p.1) p.2.val) = field U := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,k⟩,rfl⟩
    exact IntermediateField.subset_adjoin K _ ⟨(i,k.val),rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,k⟩,rfl⟩
    apply IntermediateField.adjoin.mono K _ _ ?_ (jet_mem_two (U i) (hU i) (hi.ne_zero i) k)
    rintro _ ⟨j,rfl⟩
    exact ⟨(i,j),rfl⟩

theorem exists_independent_spanning_family {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ C) :
    ∃ V : Fin (germRank U) → ℕ → ℚ,
      (∀ i, (V i : SequenceGerm) ∈ C) ∧
      LinearIndependent ℚ (fun i => (V i : SequenceGerm)) ∧
      germSpan V = germSpan U := by
  classical
  let W := germSpan U
  let : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (finite_range _)
  let B : _root_.Module.Basis (Fin (germRank U)) ℚ W := _root_.Module.finBasis ℚ W
  have rep (i : Fin (germRank U)) : ∃ v : ℕ → ℚ, (v : SequenceGerm) = (B i).val := by
    induction (B i).val using Germ.inductionOn with
    | _ v => exact ⟨v,rfl⟩
  choose V hV using rep
  have hW : W ≤ C := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hU i)
  refine ⟨V,?_,?_,?_⟩
  · intro i
    rw [hV i]
    exact hW (B i).property
  · have hfun : (fun i => (V i : SequenceGerm)) = W.subtype ∘ B := by
      funext i
      exact hV i
    rw [hfun]
    exact B.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  · change Submodule.span ℚ (range fun i => (V i : SequenceGerm)) = W
    simp only [hV]
    change Submodule.span ℚ (range (W.subtype ∘ B)) = W
    rw [range_comp,← Submodule.map_span,B.span_eq,Submodule.map_top,
      Submodule.range_subtype]

/-- The complete field has two rational coordinates per cubic germ
dimension, independent over the complete quartic--Dixon field. -/
theorem family_coordinates_over {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ C) :
    ∃ x : Fin (2*germRank U) → L, AlgebraicIndependent quarticDixon x ∧
      IntermediateField.adjoin K (range x) = field U := by
  obtain ⟨V,hV,hi,hs⟩ := exists_independent_spanning_family U hU
  let e : Fin (2*germRank U) ≃ Fin (germRank U) × Fin 2 :=
    (finCongr (Nat.mul_comm 2 (germRank U))).trans finProdFinEquiv.symm
  let x := (fun p : Fin (germRank U) × Fin 2 => jet (V p.1) p.2.val) ∘ e
  have hx : AlgebraicIndependent quarticDixon x :=
    (initial_jets_independent_over V hV hi).comp e e.injective
  have hr : range x = range (fun p : Fin (germRank U) × Fin 2 =>
      jet (V p.1) p.2.val) := by
    change range ((fun p : Fin (germRank U) × Fin 2 => jet (V p.1) p.2.val) ∘ e) = _
    rw [range_comp,e.surjective.range_eq,image_univ]
  have hg : IntermediateField.adjoin K (range x) = field U := by
    rw [hr,initial_jets_generate V hV hi,field_eq_of_germSpan_eq V U hs]
  exact ⟨x,hx,hg⟩

theorem family_coordinates {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ C) :
    QuarticRepresentativeDerivativeFields.HasCoordinates (field U) (2*germRank U) := by
  obtain ⟨x,hx,hg⟩ := family_coordinates_over U hU
  exact ⟨x,independent_restrict_intermediate (R := K) (A := L) quarticDixon x hx,hg⟩

theorem family_trdeg {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ C) :
    Algebra.trdeg K (field U) = ↑(2*germRank U) :=
  (family_coordinates U hU).trdeg

local instance cubicFractionAlgebra (n : ℕ) :
    Algebra K (FractionRing (MvPolynomial (Fin n) K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial (Fin n) K)

theorem family_rational {ι : Type*} [Fintype ι]
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ C) :
    Nonempty (FractionRing (MvPolynomial (Fin (2*germRank U)) K) ≃ₐ[K] field U) :=
  (family_coordinates U hU).rational

end
end BinomialPowerSums.CubicRepresentativeDerivativeFields
