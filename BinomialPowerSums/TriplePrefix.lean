import BinomialPowerSums.TripleTheorem

/-! # The eleven prescribed jets in the global enumeration

Every row of the two cubics and the ordinary quartic precedes every other
label. Restricting to these three labels therefore preserves the predecessor
field of each of their rows, even in an infinite selection.
-/

namespace BinomialPowerSums.QuarticJet.Triple
open CompanionJets
open scoped LaurentSeries RatFunc
noncomputable section

private theorem first_rows {t : Set Label} (i : CompanionIndex t) :
    enumeration i < 9 ↔ i.1.val ∈ triple := by
  obtain ⟨⟨f,hf⟩,j⟩ := i
  change Nat.pair (labelNumber f) j.val < 9 ↔ f ∈ triple
  constructor
  · intro h
    have h₁ := Nat.max_sq_add_min_le_pair (labelNumber f) j.val
    have h₂ := Nat.pow_le_pow_left (le_max_left (labelNumber f) j.val) 2
    have hl : labelNumber f < 3 := by
      by_contra! hn
      have := Nat.pow_le_pow_left hn 2
      omega
    cases f <;> simp [triple,labelNumber] at hl ⊢ <;> omega
  · intro h
    rcases show f = .ordinary 0 ∨ f = .ordinary 1 ∨ f = .alternating 0 from h with
      rfl|rfl|rfl
    · change Fin 2 at j
      fin_cases j
      · exact (by decide : Nat.pair 0 0 < 9)
      · exact (by decide : Nat.pair 0 1 < 9)
    · change Fin 2 at j
      fin_cases j
      · exact (by decide : Nat.pair 2 0 < 9)
      · exact (by decide : Nat.pair 2 1 < 9)
    · change Fin 1 at j
      fin_cases j
      exact (by decide : Nat.pair 1 0 < 9)

/-- The five row lengths persist in the enumerated basis of any selection. -/
theorem prefix_lengths {t : Set Label} (i : CompanionIndex t) (hi : i.1.val ∈ triple) :
    relativeDepth enumeration i = jetLength i := by
  let a : CompanionIndex (t ∩ triple) := ⟨⟨i.1.val,i.1.property,hi⟩,i.2⟩
  have he : previous (RatFunc ℂ) derivatives enumeration i = previous (RatFunc ℂ) derivatives enumeration a := by
    unfold previous
    congr 1
    ext x
    constructor
    · rintro ⟨j,hj,k,hk⟩
      have hj' : enumeration j < enumeration i := hj
      have hc := (first_rows j).mp (hj'.trans ((first_rows i).mpr hi))
      exact ⟨⟨⟨j.1.val,j.1.property,hc⟩,j.2⟩,hj',k,hk⟩
    · rintro ⟨j,hj,k,hk⟩
      exact ⟨⟨⟨j.1.val,j.1.property.1⟩,j.2⟩,hj,k,hk⟩
  have hd : relativeDepth enumeration i = relativeDepth enumeration a := by
    unfold relativeDepth
    dsimp only
    rw [he]
    rfl
  exact hd.trans (relative_lengths Set.inter_subset_right _ (enumeration_injective _) a)

end
end BinomialPowerSums.QuarticJet.Triple
