import BinomialPowerSums.JetOrbitSharp

/-!
# Exact increments from a single lower bound

In a finite selection equality of the total transcendence degree
forces each upper bound to be attained. This equivalence compares
the literal tuple, the full derivative field and the successive
degrees, without assuming a monodromy or a group calculation.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℂ

section
variable {t : Set Label} [Fintype t]

theorem relativeDepth_eq_of_lower_bound (ord : CompanionIndex t → ℕ)
    (ho : OrderedHomogeneous ord) (hi : Function.Injective ord)
    (hl : ↑(∑ f : t, f.val.contribution) ≤ Algebra.trdeg K (jetField t)) :
    relativeDepth ord = jetLength := by
  have ht := le_antisymm (jetField_trdeg_le_prescribed t) hl
  have he : (∑ i, relativeDepth ord i) = ∑ i : CompanionIndex t, jetLength i := by
    rw [total_prescribed]
    exact_mod_cast ((relativeDepth_increments ord).total hi).symm.trans ht
  funext i
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ =>
    relativeDepth_le_prescribed ord ho j)).mp he i (Finset.mem_univ _)

theorem increments_iff_lower_bound (ord : CompanionIndex t → ℕ)
    (ho : OrderedHomogeneous ord) (hi : Function.Injective ord) :
    Increments K derivatives ord jetLength ↔
      ↑(∑ f : t, f.val.contribution) ≤ Algebra.trdeg K (jetField t) := by
  constructor
  · intro h
    rw [← total_prescribed]
    exact (h.total hi).ge
  intro hl
  rw [← relativeDepth_eq_of_lower_bound ord ho hi hl]
  exact relativeDepth_increments ord

theorem prescribed_iff_trdeg (t : Set Label) [Fintype t] :
    AlgebraicIndependent K (jetTuple t) ↔
      Algebra.trdeg K (jetField t) = ↑(∑ f : t, f.val.contribution) := by
  rw [← jetTuple_basis_iff]
  constructor
  · intro hb
    rw [← hb.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Fintype.card_sigma,
      ← total_prescribed t]
    simp only [Fintype.card_fin]
  intro ht
  have he := relativeDepth_eq_of_lower_bound _ (ordered_enumeration t)
    (enumeration_injective t) ht.ge
  have hb := enumerated_basis t
  rw [he] at hb
  exact hb

end

/-- For the unrestricted theorem, only the lower estimate is needed.
The upper estimate and identification of the initial blocks are automatic. -/
theorem degreeSteps_iff_lower_bound :
    DegreeSteps ↔ ∀ (t : Set Label) [Fintype t],
      ↑(∑ f : t, f.val.contribution) ≤ Algebra.trdeg K (jetField t) := by
  constructor
  · intro hd t _
    exact (hd.trdeg_eq t).ge
  intro hl t ht
  let : Fintype t := ht.fintype
  exact ⟨enumeration,enumeration_injective t,(increments_iff_lower_bound _
    (ordered_enumeration t) (enumeration_injective t)).mpr (hl t)⟩

theorem degreeSteps_iff_finiteJetIndependence : DegreeSteps ↔ FiniteJetIndependence := by
  refine ⟨DegreeSteps.finite_jets,fun hj => degreeSteps_iff_lower_bound.mpr ?_⟩
  intro t _
  apply Eq.ge
  apply (prescribed_iff_trdeg t).mp
  let e (z : JetIndex t) : Σ f : t, Σ j : Fin f.val.width, Fin (f.val.depth j) :=
    ⟨z.1.1,z.1.2,z.2⟩
  have he : Function.Injective e := by
    intro i j h
    exact congrArg (fun z : Σ f : t, Σ j : Fin f.val.width, Fin (f.val.depth j) =>
      (⟨⟨z.1,z.2.1⟩,z.2.2⟩ : JetIndex t)) h
  exact AlgebraicIndependent.of_comp (jetField t).val ((hj t (Set.toFinite _)).comp e he)

end
end BinomialPowerSums.CompanionJets
