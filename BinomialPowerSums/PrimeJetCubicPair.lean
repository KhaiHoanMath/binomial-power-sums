import BinomialPowerSums.PrimeJetSix
import BinomialPowerSums.PrimeJetFranelGeneration

/-! # Theorem 12.1 for both cubic labels together

Three series occur, namely the Dixon period and the two ordinary Franel
companions. Each contributes its value and its first derivative. The field
they generate already contains every higher derivative, by the two
Picard–Fuchs equations.
-/

namespace BinomialPowerSums.PrimeJet.CubicPair

open CompanionJets
open scoped LaurentSeries RatFunc
noncomputable section

abbrev labels : Set Label := {Label.ordinary 0, Label.alternating 0}

private abbrev indices := Fin 2 ⊕ (Σ _ : Fin (Label.ordinary 0).width, Fin 2)
private abbrev dixon := fun n ↦ (alternating 3 n : ℚ)

private theorem ordinary_depth (j : Fin (Label.ordinary 0).width) :
    (Label.ordinary 0).depth j = 2 := by
  change Fin 2 at j
  fin_cases j <;> rfl

private def altRow : CompanionIndex labels :=
  ⟨⟨Label.alternating 0, Or.inr rfl⟩, ⟨0, by decide⟩⟩

private def position : indices → JetIndex labels
  | .inl k => ⟨altRow,k⟩
  | .inr ⟨j,k⟩ => ⟨⟨⟨Label.ordinary 0, Or.inl rfl⟩, j⟩, Fin.cast (ordinary_depth j).symm k⟩

private theorem position_surjective : Function.Surjective position := by
  rintro ⟨⟨⟨f,hf⟩,j⟩,k⟩
  rcases show f = Label.ordinary 0 ∨ f = Label.alternating 0 from hf with rfl | rfl
  · have hk : k.val < (Label.ordinary 0).depth j := k.isLt
    rw [ordinary_depth] at hk
    exact ⟨.inr ⟨j,⟨k.val,hk⟩⟩,rfl⟩
  · have h (i : CompanionIndex labels) (hi : i = altRow) (l : Fin (jetLength i)) :
        ∃ z, position z = ⟨i,l⟩ := by
      subst i
      exact ⟨.inl l,rfl⟩
    refine h _ ?_ k
    have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (by
      have hj : j.val < 1 := j.isLt
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj))
    rw [hj]
    rfl

private theorem dixon_eq :
    Companions.alternatingCompanion 3 0 = dixon := by ext n; simp [dixon]

private theorem position_value :
    ((jetField labels).val ∘ jetTuple labels) ∘ position =
      Sum.elim (fun k : Fin 2 ↦ jet dixon k.val) cubicInitialJets := by
  funext i
  rcases i with k | ⟨j,k⟩
  · change jet (Companions.alternatingCompanion 3 0) k.val = jet dixon k.val
    rw [dixon_eq]
  · rfl

/-- Equality of fields inside the Laurent series field, independent of the
transcendence argument. -/
private theorem field_eq :
    jetField labels = IntermediateField.adjoin (RatFunc ℂ) (Set.range
      (Sum.elim (fun k : Fin 2 ↦ jet dixon k.val) cubicInitialJets)) := by
  let E := IntermediateField.adjoin (RatFunc ℂ) (Set.range
    (Sum.elim (fun k : Fin 2 ↦ jet dixon k.val) cubicInitialJets))
  have ho : cubicJetField ≤ E := by
    rw [cubic_jet_generation]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨z,rfl⟩
    exact ⟨.inr z,rfl⟩
  have ha : IntermediateField.adjoin (RatFunc ℂ) (Set.range (jet dixon)) ≤ E := by
    rw [Dixon.cubic_derivative_field]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨k,rfl⟩
    exact ⟨.inl k,rfl⟩
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨⟨f,hf⟩,j⟩,-,n,rfl⟩
    rcases show f = Label.ordinary 0 ∨ f = Label.alternating 0 from hf with rfl | rfl
    · exact ho (IntermediateField.subset_adjoin _ _ ⟨⟨j,n⟩,rfl⟩)
    · change Fin 1 at j
      fin_cases j
      change jet (Companions.alternatingCompanion 3 0) n ∈ E
      rw [dixon_eq]
      exact ha (IntermediateField.subset_adjoin _ _ (Set.mem_range_self n))
  · rw [← position_value]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact (jetTuple labels (position i)).property

/-- The tuple of six entries generates the field of all derivatives. -/
theorem generates :
    IntermediateField.adjoin (RatFunc ℂ) (Set.range (jetTuple labels)) = ⊤ := by
  apply IntermediateField.lift_injective (jetField labels)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  change IntermediateField.adjoin (RatFunc ℂ)
    (Set.range ((jetField labels).val ∘ jetTuple labels)) = jetField labels
  rw [← position_surjective.range_comp _, position_value]
  exact field_eq.symm

private theorem position_injective : Function.Injective position := by
  have hi : AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun k : Fin 2 ↦ jet dixon k.val) cubicInitialJets) := cubic_six
  rw [← position_value] at hi
  exact Function.Injective.of_comp hi.injective

/-- Theorem 12.1, simultaneously for the ordinary and alternating cubes. -/
theorem transcendence_basis : IsTranscendenceBasis (RatFunc ℂ) (jetTuple labels) := by
  let e : indices ≃ JetIndex labels := Equiv.ofBijective position
    ⟨position_injective,position_surjective⟩
  have hi : AlgebraicIndependent (RatFunc ℂ) (jetTuple labels) := by
    apply AlgebraicIndependent.of_comp (jetField labels).val
    have hj : AlgebraicIndependent (RatFunc ℂ) (((jetField labels).val ∘ jetTuple labels) ∘ e) := by
      rw [show (e : indices → JetIndex labels) = position from rfl, position_value]
      exact cubic_six
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
      hj.comp e.symm e.symm.injective
  apply hi.isTranscendenceBasis_iff_isAlgebraic.mpr
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hm : x ∈ IntermediateField.adjoin (RatFunc ℂ) (Set.range (jetTuple labels)) := by
    rw [generates]
    exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (A := jetField labels)
    (⟨x,hm⟩ : IntermediateField.adjoin (RatFunc ℂ) (Set.range (jetTuple labels)))

/-- The combined transcendence degree is six. -/
theorem trdeg : Algebra.trdeg (RatFunc ℂ) (jetField labels) = 6 := by
  let e : indices ≃ JetIndex labels := Equiv.ofBijective position
    ⟨position_injective,position_surjective⟩
  rw [← transcendence_basis.cardinalMk_eq_trdeg, ← Cardinal.mk_congr e]
  norm_num [indices, Fintype.card_sigma, Label.width]

end
end BinomialPowerSums.PrimeJet.CubicPair
