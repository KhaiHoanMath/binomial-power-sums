import BinomialPowerSums.FifthPartialRepresentativeJets

/-!
# The derivative field depends only on the rational solution span

For a finite family of rational fifth-power solutions, the field generated
by every derivative has transcendence degree four times the dimension of
the rational span of the solution germs. This includes dependent families
and the zero-dimensional case. The field is purely transcendental, with
four rational coordinates per basis germ.

The comparison lemma is independent of the recurrence: rationally spanning
one family of sequence germs by another gives an inclusion of their complete
derivative fields. In particular, changing finitely many coefficients or
replacing a family by another with the same rational span preserves its
field exactly.
-/

namespace BinomialPowerSums.FifthPartialRepresentatives

open CompanionJets Filter Set
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 10000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "S" => Label.solutions (Label.ordinary 2)

/-- The rational span of a finite family of rational sequence germs. -/
def germSpan {ι : Type*} (U : ι → ℕ → ℚ) : Submodule ℚ SequenceGerm :=
  Submodule.span ℚ (range fun i => (U i : SequenceGerm))

/-- Every rational expression of germs preserves complete derivative-field
containment, including the rational corrections caused by finite prefixes. -/
theorem field_le_of_germSpan_le {ι κ : Type*} [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ) (h : germSpan U ≤ germSpan V) :
    field U ≤ field V := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨⟨i,n⟩,rfl⟩
  apply jet_mem_of_germ_mem_span (v := V)
    (h (Submodule.subset_span (mem_range_self i))) n (field V).toSubalgebra
  intro j d _
  exact IntermediateField.subset_adjoin K _ ⟨(j,d),rfl⟩

/-- The complete derivative field is determined by the rational span of
the germs, not by the chosen representatives or their exceptional prefixes. -/
theorem field_eq_of_germSpan_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → ℕ → ℚ) (V : κ → ℕ → ℚ) (h : germSpan U = germSpan V) :
    field U = field V :=
  le_antisymm (field_le_of_germSpan_le U V h.le)
    (field_le_of_germSpan_le V U h.ge)

/-- The number of rationally independent solution germs in a family. -/
def germRank {ι : Type*} (U : ι → ℕ → ℚ) : ℕ :=
  _root_.Module.finrank ℚ (germSpan U)

section Family

variable {ι : Type*} [Fintype ι] (U : ι → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) ∈ S)
include hU

local instance : Algebra K (field U) := (field U).toSubalgebra.algebra

omit [Fintype ι] in
/-- The fifth-power solution space has three rational dimensions. -/
theorem germRank_le_three : germRank U ≤ 3 := by
  let : FiniteDimensional ℚ S :=
    FiniteDimensional.of_finrank_pos (by rw [solutions_finrank]; decide)
  have h : germSpan U ≤ S := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hU i)
  exact (Submodule.finrank_mono h).trans_eq solutions_finrank

/-- Select representatives of a rational basis of the family's germ span. -/
theorem exists_independent_spanning_family :
    ∃ V : Fin (germRank U) → ℕ → ℚ,
      (∀ i, (V i : SequenceGerm) ∈ S) ∧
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
  have hW : W ≤ S := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hU i)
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

/-- A finite rational solution family has precisely four transcendental
degrees for each dimension of its rational germ span. -/
theorem trdeg_eq_four_mul_germRank :
    Algebra.trdeg K (field U) = ↑(4*germRank U) := by
  obtain ⟨V,hV,hi,hs⟩ := exists_independent_spanning_family U hU
  have he := (IntermediateField.equivOfEq (field_eq_of_germSpan_eq V U hs)).trdeg_eq
  exact he.symm.trans (by
    simpa only [Fintype.card_fin] using trdeg_eq_four_mul_card V hV hi)

local instance : Algebra K
    (FractionRing (MvPolynomial (Fin (germRank U) × Fin 4) K)) :=
  OreLocalization.instAlgebra (R₀ := K)
    (R := MvPolynomial (Fin (germRank U) × Fin 4) K)

/-- A complete derivative field of rational fifth-power solutions is a
rational function field, even when its original generating family is dependent. -/
theorem rational_field_of_germRank :
    Nonempty (FractionRing (MvPolynomial (Fin (germRank U) × Fin 4) K) ≃ₐ[K] field U) := by
  obtain ⟨V,hV,hi,hs⟩ := exists_independent_spanning_family U hU
  exact ⟨(rationalEquiv V hV hi (fun _ => 0)).trans
    (IntermediateField.equivOfEq (field_eq_of_germSpan_eq V U hs))⟩

end Family

end
end BinomialPowerSums.FifthPartialRepresentatives
