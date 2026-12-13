import BinomialPowerSums.SeedJetGlobalBasis
import BinomialPowerSums.PrimeJetDegree

/-! # Lengths of initial derivative blocks

For a single label, adjoining the companions in increasing index gives
a positive relative transcendence degree at every step. The two cubic
labels also attain their respective degree bounds, so their lengths
coincide with the predicted ones for every ordering.
-/

namespace BinomialPowerSums.CompanionJets

open scoped LaurentSeries RatFunc
noncomputable section

/-- Natural ordering of the companions of one label. -/
def singletonOrder {f : Label} (i : CompanionIndex {f}) : ℕ := i.2.val

theorem singletonOrder_injective (f : Label) :
    Function.Injective (singletonOrder (f := f)) := by
  rintro ⟨⟨g, hg⟩, j⟩ ⟨⟨k, hk⟩, l⟩ h
  have h₁ : g = f := hg
  have h₂ : k = f := hk
  subst g k
  rw [show j = l from Fin.ext h]

/-- No companion is omitted when the label is considered alone and the
rows are adjoined in order. -/
theorem singleton_relativeDepth_pos {f : Label} (i : CompanionIndex {f}) :
    0 < relativeDepth singletonOrder i := by
  have h : 0 < Algebra.trdeg (previous (RatFunc ℂ) derivatives singletonOrder i)
      (IntermediateField.adjoin (previous (RatFunc ℂ) derivatives singletonOrder i)
        (Set.range (derivatives i))) := by
    by_cases hi : 0 < i.2.val
    · apply PrimeJet.increment_positive singletonOrder i hi
      intro j hj
      right
      apply Prod.Lex.toLex_lt_toLex.mpr
      have he : j.1.val = i.1.val := congrArg Subtype.val (Subsingleton.elim j.1 i.1)
      exact .inr ⟨congrArg PrimeJet.scale he, hj⟩
    · apply PrimeJet.positive_degree
      have hz : i.2.val = 0 := Nat.eq_zero_of_not_pos hi
      have hp : previous (RatFunc ℂ) derivatives singletonOrder i = ⊥ := by
        unfold previous
        have he : rows derivatives {j : CompanionIndex {f} | singletonOrder j < singletonOrder i} = ∅ := by
          ext a
          simp [rows, singletonOrder, hz]
        rw [he, IntermediateField.adjoin_empty]
      rw [hp]
      change Transcendental (⊥ : IntermediateField (RatFunc ℂ) (LaurentSeries ℂ))
        (series (i.1.val.companion i.2))
      rw [show i.2 = i.1.val.seedIndex from Fin.ext hz]
      exact (LucasRelations.seed_transcendental i.1.val).extendScalars _
  rw [relativeDepth_increments singletonOrder i] at h
  exact_mod_cast h

/-- On a singleton the global pairing enumeration gives the same predecessor
fields as increasing companion index. -/
theorem singleton_enumeration_eq {f : Label} (i : CompanionIndex {f}) :
    relativeDepth enumeration i = relativeDepth singletonOrder i := by
  have he : previous (RatFunc ℂ) derivatives enumeration i =
      previous (RatFunc ℂ) derivatives singletonOrder i := by
    have hp : {j : CompanionIndex {f} | enumeration j < enumeration i} =
        {j : CompanionIndex {f} | singletonOrder j < singletonOrder i} := by
      ext j
      have hf : j.1.val = i.1.val := congrArg Subtype.val (Subsingleton.elim j.1 i.1)
      simp only [Set.mem_ofPred_eq, enumeration, singletonOrder]
      have heq : labelNumber j.1.val = labelNumber i.1.val := congrArg labelNumber hf
      rw [heq]
      have hmono : StrictMono (Nat.pair (labelNumber i.1.val)) :=
        fun _ _ h ↦ Nat.pair_lt_pair_right _ h
      exact hmono.lt_iff_lt
    unfold previous
    rw [hp]
  unfold relativeDepth
  dsimp only
  rw [he]

theorem singleton_enumerated_lengths {f : Label} (i : CompanionIndex {f}) :
    0 < relativeDepth enumeration i ∧ relativeDepth enumeration i ≤ f.order := by
  have hf : i.1.val = f := i.1.property
  exact ⟨(singleton_relativeDepth_pos i).trans_eq (singleton_enumeration_eq i).symm,
    (relativeDepth_le enumeration i).trans_eq (congrArg Label.order hf)⟩

theorem singleton_relative_basis (f : Label) :
    IsTranscendenceBasis (RatFunc ℂ)
      (initialTuple (RatFunc ℂ) (derivatives (t := {f})) (relativeDepth singletonOrder)) :=
  finite_relative_basis {f} _ (singletonOrder_injective f)

/-- Equality in the joint degree bound forces equality at each step. -/
theorem relativeDepth_eq_order_of_total {t : Set Label} [Fintype t]
    (ord : CompanionIndex t → ℕ) (hinj : Function.Injective ord)
    (ht : Algebra.trdeg (RatFunc ℂ) (jetField t) = ↑(∑ f : t, f.val.width * f.val.order))
    (i : CompanionIndex t) : relativeDepth ord i = i.1.val.order := by
  have he := ((relativeDepth_increments ord).total hinj).symm.trans ht
  have hs : ∑ j, relativeDepth ord j = ∑ j : CompanionIndex t, j.1.val.order := by
    rw [Fintype.sum_sigma (fun j : CompanionIndex t ↦ j.1.val.order)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast he
  by_contra h
  have hlt := (relativeDepth_le ord i).lt_of_ne h
  exact (Finset.sum_lt_sum (s := Finset.univ) (fun j _ ↦ relativeDepth_le ord j)
    ⟨i, Finset.mem_univ _, hlt⟩).ne hs

theorem ordinary_cubic_relativeDepth
    (ord : CompanionIndex {Label.ordinary 0} → ℕ) (hinj : Function.Injective ord)
    (i : CompanionIndex {Label.ordinary 0}) : relativeDepth ord i = jetLength i := by
  rw [relativeDepth_eq_order_of_total ord hinj (by
    rw [PrimeJet.cubic_singleton_trdeg]
    norm_num [Label.width, Label.order])]
  obtain ⟨⟨f, hf⟩, j⟩ := i
  have he : f = Label.ordinary 0 := hf
  subst f
  change (Label.ordinary 0).order = (Label.ordinary 0).depth j
  change Fin 2 at j
  fin_cases j <;> rfl

theorem alternating_cubic_relativeDepth
    (ord : CompanionIndex {Label.alternating 0} → ℕ) (hinj : Function.Injective ord)
    (i : CompanionIndex {Label.alternating 0}) : relativeDepth ord i = jetLength i := by
  rw [relativeDepth_eq_order_of_total ord hinj (by
    rw [PrimeJet.Dixon.cubic_singleton_trdeg]
    norm_num [Label.width, Label.order])]
  obtain ⟨⟨f, hf⟩, j⟩ := i
  have he : f = Label.alternating 0 := hf
  subst f
  change (Label.alternating 0).order = (Label.alternating 0).depth j
  change Fin 1 at j
  fin_cases j
  rfl

end
end BinomialPowerSums.CompanionJets
