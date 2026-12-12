import BinomialPowerSums.PrimeJetIndependence
import BinomialPowerSums.CompanionJetsCriterion

/-! # Lower bounds on the differential field increments in §12

These results apply directly to the fields used in `DegreeSteps`.
Predecessors can include all seeds and all lower positive stages.
-/

namespace BinomialPowerSums.PrimeJet

open CompanionJets Set
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem positive_degree {K L : Type} [Field K] [Field L] [Algebra K L]
    {u : ℕ → L} (h : Transcendental K (u 0)) :
    0 < Algebra.trdeg K (IntermediateField.adjoin K (range u)) := by
  let E := IntermediateField.adjoin K (range u)
  let x : E := ⟨u 0, IntermediateField.subset_adjoin _ _ (mem_range_self 0)⟩
  have ht : AlgebraicIndependent K (fun _ : Unit ↦ u 0) :=
    algebraicIndependent_unique_type_iff.mpr h
  have he : AlgebraicIndependent K (fun _ : Unit ↦ x) := AlgebraicIndependent.of_comp E.val ht
  exact zero_lt_one.trans_le (by simpa using he.cardinalMk_le_trdeg)

theorem increment_positive {t : Set Label} (ord : CompanionIndex t → ℕ)
    (i : CompanionIndex t) (hi : 0 < i.2.val)
    (hprev : ∀ j, ord j < ord i → j.2.val = 0 ∨
      stage j.1.val j.2.val < stage i.1.val i.2.val) :
    let E := previous (RatFunc ℂ) derivatives ord i
    0 < Algebra.trdeg E (IntermediateField.adjoin E (range (derivatives i))) := by
  apply positive_degree
  apply (companion_row i.1.val i.2).transcendental hi
  rintro _ ⟨j,hj,d,rfl⟩
  rcases hprev j hj with hz | hlt
  · exact Or.inl ⟨j.1.val, j.2, hz, d, rfl⟩
  · exact Or.inr ⟨j.1.val, j.2, _, companion_row j.1.val j.2, hlt, d, rfl⟩

/-- For one exponent no ordering hypothesis is needed. -/
theorem single_label_positive (f : Label) (i : Fin f.width) (hi : 0 < i.val) :
    let y := fun j ↦ jet (f.companion j)
    let E := previous (RatFunc ℂ) y Fin.val i
    0 < Algebra.trdeg E (IntermediateField.adjoin E (range (y i))) := by
  apply positive_degree
  apply (companion_row f i).transcendental hi
  rintro _ ⟨j,hj,d,rfl⟩
  have hlt : stage f j.val < stage f i.val :=
    Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,hj⟩)
  exact Or.inr ⟨f, j, _, companion_row f j, hlt, d, rfl⟩

end
end BinomialPowerSums.PrimeJet
