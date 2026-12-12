import BinomialPowerSums.CompanionJetsCriterion

/-! # The full family of companions

The union of the finite jet bases is still a transcendence basis.
Maximality needs a separate argument from independence, because
transcendence degree alone cannot detect a missing element of an
infinite basis.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped LaurentSeries RatFunc PowerSeries
noncomputable section

abbrev JetIndex (t : Set Label) := Σ i : CompanionIndex t, Fin (jetLength i)

abbrev jetField (t : Set Label) :=
  IntermediateField.adjoin (RatFunc ℂ) (rows (derivatives (t := t)) univ)

private theorem field_mono {s t : Set Label} (h : s ⊆ t) :
    jetField s ≤ jetField t := by
  apply IntermediateField.adjoin.mono
  rintro _ ⟨⟨f, j⟩, -, k, rfl⟩
  exact ⟨⟨⟨f.val, h f.property⟩, j⟩, Set.mem_univ _, k, rfl⟩

private theorem finite_support {a : LaurentSeries ℂ} (ha : a ∈ jetField univ) :
    ∃ t : Set Label, t.Finite ∧ a ∈ jetField t := by
  induction ha using IntermediateField.adjoin_induction with
  | mem a h =>
    obtain ⟨⟨f, j⟩, -, k, rfl⟩ := h
    refine ⟨{f.val}, finite_singleton _, IntermediateField.subset_adjoin _ _ ?_⟩
    exact ⟨⟨⟨f.val, rfl⟩, j⟩, Set.mem_univ _, k, rfl⟩
  | algebraMap b => exact ⟨∅, finite_empty, (jetField ∅).algebraMap_mem b⟩
  | inv a _ h =>
    obtain ⟨t, ht, hm⟩ := h
    exact ⟨t, ht, (jetField t).inv_mem hm⟩
  | add a b _ _ ha hb =>
    obtain ⟨s, hs, hx⟩ := ha
    obtain ⟨t, ht, hy⟩ := hb
    exact ⟨s ∪ t, hs.union ht, (jetField _).add_mem
      (field_mono subset_union_left hx) (field_mono subset_union_right hy)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s, hs, hx⟩ := ha
    obtain ⟨t, ht, hy⟩ := hb
    exact ⟨s ∪ t, hs.union ht, (jetField _).mul_mem
      (field_mono subset_union_left hx) (field_mono subset_union_right hy)⟩

private def forgetIndex (t : Set Label) (z : JetIndex t) : JetIndex univ :=
  ⟨⟨⟨z.1.1.val, mem_univ _⟩, z.1.2⟩, z.2⟩

private theorem forget_injective (t : Set Label) : Function.Injective (forgetIndex t) := by
  rintro ⟨⟨⟨f, hf⟩, j⟩, k⟩ ⟨⟨⟨g, hg⟩, l⟩, n⟩ h
  have he : f = g := congrArg (fun z ↦ z.1.1.val) h
  subst g
  have h' : j.val = l.val := congrArg (fun z ↦ z.1.2.val) h
  have hj := Fin.ext h'
  subst l
  have h'' : k.val = n.val := congrArg (fun z ↦ z.2.val) h
  rw [Fin.ext h'']

theorem DegreeSteps.all_selected (h : DegreeSteps) :
    AlgebraicIndependent (RatFunc ℂ)
      (initialTuple (RatFunc ℂ) (derivatives (t := univ)) jetLength) := by
  let y (t : Set Label) := initialTuple (RatFunc ℂ) (derivatives (t := t)) jetLength
  change AlgebraicIndependent (RatFunc ℂ) (y univ)
  refine algebraicIndependent_of_finite_type fun s hs ↦ ?_
  let t : Set Label := (fun z : JetIndex univ ↦ z.1.1.val) '' s
  have ht : t.Finite := hs.image _
  let e (z : s) : JetIndex t :=
    ⟨⟨⟨z.val.1.1.val, ⟨z.val, z.property, rfl⟩⟩, z.val.1.2⟩, z.val.2⟩
  apply AlgebraicIndependent.of_comp (jetField univ).val
  refine ((h.transcendence_basis t ht).1.map' (f := (jetField t).val)
    (jetField t).val.injective).comp e ?_
  intro a b hab
  exact Subtype.ext (congrArg (forgetIndex t) hab)

/-- A subtuple already accounting for the transcendence degree of a
smaller field ensures algebraicity of each of its elements over the
entire tuple. This applies even when the larger tuple is infinite. -/
private theorem algebraic_of_subtuple {K L I J : Type} [Field K] [Field L] [Algebra K L]
    {A B : IntermediateField K L} (y : I → A) (z : J → B)
    (hi : AlgebraicIndependent K y) (hb : IsTranscendenceBasis K z)
    (e : J → I) (he : Function.Injective e) (hinc : ∀ j, (z j).val = (y (e j)).val)
    (x : A) (hx : x.val ∈ B) :
    IsAlgebraic (Algebra.adjoin K (range y)) x := by
  let a : B := ⟨x.val, hx⟩
  by_contra ht
  have hx' := ((hi.option_iff_transcendental x).mpr ht).comp
    (Option.map e) (Option.map_injective he)
  have hsmall : AlgebraicIndependent K (fun o : Option J ↦ o.elim a z) := by
    apply AlgebraicIndependent.of_comp B.val
    have hfun : B.val ∘ (fun o : Option J ↦ o.elim a z) =
        A.val ∘ ((fun o : Option I ↦ o.elim x y) ∘ Option.map e) := by
      funext o
      cases o with
      | none => rfl
      | some j => exact hinc j
    rw [hfun]
    exact hx'.map' (f := A.val) A.val.injective
  exact ((hb.1.option_iff_transcendental a).mp hsmall) (hb.isAlgebraic.1 a)

private theorem basis_of_local {K L I T : Type} [Field K] [Field L] [Algebra K L]
    (A : IntermediateField K L) (B : T → IntermediateField K L) (J : T → Type)
    (y : I → A) (z : ∀ t, J t → B t) (hi : AlgebraicIndependent K y)
    (hb : ∀ t, IsTranscendenceBasis K (z t))
    (e : ∀ t, J t → I) (he : ∀ t, Function.Injective (e t))
    (hinc : ∀ t j, (z t j).val = (y (e t j)).val)
    (hcover : ∀ x ∈ A, ∃ t, x ∈ B t) :
    IsTranscendenceBasis K y := by
  refine hi.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨fun x ↦ ?_⟩
  obtain ⟨t, ht⟩ := hcover x.val x.property
  exact algebraic_of_subtuple y (z t) hi (hb t) (e t) (he t) (hinc t) x ht

abbrev FiniteLabels := {t : Set Label // t.Finite}
abbrev jetTuple (t : Set Label) : JetIndex t → jetField t :=
  initialTuple (RatFunc ℂ) (derivatives (t := t)) jetLength

private theorem cover_all : ∀ x ∈ jetField univ, ∃ t : FiniteLabels, x ∈ jetField t.val := by
  intro x hx
  obtain ⟨t, ht, hm⟩ := finite_support hx
  exact ⟨⟨t, ht⟩, hm⟩

private theorem incl_value (t : FiniteLabels) (j : JetIndex t.val) :
    (jetTuple t.val j).val = (jetTuple univ (forgetIndex t.val j)).val := rfl

/-- The union over all labels is a transcendence basis for the entire
field of jets. -/
theorem DegreeSteps.all_labels (h : DegreeSteps) :
    IsTranscendenceBasis (RatFunc ℂ) (jetTuple univ) :=
  basis_of_local (K := RatFunc ℂ) (L := LaurentSeries ℂ)
    (T := FiniteLabels) (I := JetIndex univ)
    (jetField univ) (fun t ↦ jetField t.val) (fun t ↦ JetIndex t.val)
    (jetTuple univ) (fun t ↦ jetTuple t.val) h.all_selected
    (fun t ↦ h.transcendence_basis t.val t.property)
    (fun t ↦ forgetIndex t.val) (fun t ↦ forget_injective t.val)
    incl_value cover_all

end
end BinomialPowerSums.CompanionJets
