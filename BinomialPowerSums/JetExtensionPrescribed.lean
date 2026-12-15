import BinomialPowerSums.JetExtensionComplete

/-!
# Theorem 12.1 for the four families F₃, F₄, F₅, T₃

For every subcollection the literal prescribed tuple is a transcendence
basis and generates the full derivative field. Each successive relative
transcendence degree is the prescribed length, for every injective ordering
of the individual companions.
-/

namespace BinomialPowerSums.JetExtension

open CompanionJets Companions
open FifthComplex (K L)
open scoped RatFunc LaurentSeries
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Three ordinary exponents and the signed cubic. -/
def labels : Set Label := insert (.ordinary 2) QuarticJet.triple

theorem labels_finite : labels.Finite := by simp [labels,QuarticJet.triple]

private theorem fifth_depth (i : Fin (Label.ordinary 2).width) :
    (Label.ordinary 2).depth i = 4 := by
  change Fin 3 at i
  fin_cases i <;> rfl

private def indexInfo : CompleteIndex → Label × ℕ × ℕ
  | .inl p => (.ordinary 2,p.1.val,p.2.val)
  | .inr i => (i.1.1.val,i.1.2.val,i.2.val)

variable {s : Set Label}

local instance fourJetsAlgebra (s : Set Label) : Algebra K (jetField s) :=
  (jetField s).toSubalgebra.algebra

private theorem index_exists (hs : s ⊆ labels) (i : JetIndex s) :
    ∃ p : CompleteIndex, indexInfo p = (i.1.1.val,i.1.2.val,i.2.val) ∧
      complete p = (jetTuple s i).val := by
  obtain ⟨⟨⟨l,hl⟩,j⟩,d⟩ := i
  rcases show l = .ordinary 2 ∨ l ∈ QuarticJet.triple from hs hl with rfl|hm
  · have hn : d.val < 4 := by
      rw [← fifth_depth j]
      exact d.isLt
    exact ⟨.inl (j,⟨d.val,hn⟩),rfl,rfl⟩
  · exact ⟨.inr ⟨⟨⟨l,hm⟩,j⟩,d⟩,rfl,rfl⟩

theorem prescribed_independent (hs : s ⊆ labels) : AlgebraicIndependent K (jetTuple s) := by
  choose e he he' using index_exists hs
  have hi : Function.Injective e := by
    rintro ⟨⟨⟨a,ha⟩,i⟩,k⟩ ⟨⟨⟨b,hb⟩,j⟩,l⟩ h
    have heq := congrArg indexInfo h
    rw [he,he] at heq
    obtain ⟨hab,hij,hkl⟩ := (show a = b ∧ i.val = j.val ∧ k.val = l.val by
      exact ⟨(Prod.mk.inj heq).1, Prod.mk.inj (Prod.mk.inj heq).2⟩)
    subst b
    have hj := Fin.ext hij
    subst j
    rw [Fin.ext hkl]
  apply AlgebraicIndependent.of_comp (jetField s).val
  rw [show ⇑(jetField s).val ∘ jetTuple s = complete ∘ e from funext fun i => (he' i).symm]
  exact twenty_three_independent.comp e hi

theorem initial_mem (l : Label) (hl : l ∈ labels) (i : Fin l.width) (k : ℕ) :
    jet (l.companion i) k ∈ IntermediateField.adjoin K
      (Set.range (fun n : Fin (l.depth i) => jet (l.companion i) n.val)) := by
  rcases show l = .ordinary 2 ∨ l ∈ QuarticJet.triple from hl with rfl|hm
  · obtain ⟨m,hm,A,hA,b,he⟩ := jet_equation _ i
    refine IntermediateField.adjoin.mono _ _ _ ?_ (jet_mem_of_equation _ A hA b he k)
    rintro _ ⟨n,rfl⟩
    exact ⟨⟨n.val,n.isLt.trans_le (hm.trans_eq (fifth_depth i).symm)⟩,rfl⟩
  · exact QuarticJet.initial_mem l hm i k

theorem generates (hs : s ⊆ labels) :
    IntermediateField.adjoin K (Set.range (jetTuple s)) = ⊤ := by
  apply IntermediateField.lift_injective (jetField s)
  rw [IntermediateField.lift_adjoin,IntermediateField.lift_top]
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨l,i⟩,_,k,rfl⟩
    refine IntermediateField.adjoin.mono _ _ _ ?_ (initial_mem l.val (hs l.property) i k)
    rintro _ ⟨n,rfl⟩
    let z : JetIndex s := ⟨⟨l,i⟩,n⟩
    exact ⟨jetTuple s z,Set.mem_range_self z,rfl⟩

theorem basis (hs : s ⊆ labels) : IsTranscendenceBasis K (jetTuple s) := by
  apply (prescribed_independent hs).isTranscendenceBasis_iff_isAlgebraic.mpr
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin K (Set.range (jetTuple s)) := by
    rw [generates hs]
    trivial
  exact isAlgebraic_algebraMap (A := jetField s)
    (⟨x,hx⟩ : IntermediateField.adjoin K (Set.range (jetTuple s)))

theorem trdeg (hs : s ⊆ labels) [Fintype s] :
    Algebra.trdeg K (jetField s) = ↑(∑ i : CompanionIndex s, jetLength i) := by
  rw [← (basis hs).cardinalMk_eq_trdeg,Cardinal.mk_fintype,Fintype.card_sigma]
  simp only [Fintype.card_fin]

private theorem length_bound (hs : s ⊆ labels) (ord : CompanionIndex s → ℕ)
    (i : CompanionIndex s) : relativeDepth ord i ≤ jetLength i := by
  by_cases h0 : i.1.val = Label.ordinary 1 ∧ i.2.val = 0
  · have he : i.1.val.companion i.2 = ordinaryCompanion 4 0 := by
      rw [show i.2 = i.1.val.seedIndex from Fin.ext h0.2,h0.1]
      rfl
    have hl : jetLength i = 2 := by
      rw [jetLength,show i.2 = i.1.val.seedIndex from Fin.ext h0.2,Label.seed_depth,h0.1]
      rfl
    rw [hl]
    have hm : (relativeDepth ord i : Cardinal) ≤ 2 := by
      rw [← relativeDepth_increments ord i, derivatives,he]
      exact QuarticJet.seed_trdeg_le _
    exact_mod_cast hm
  · refine (relativeDepth_le ord i).trans_eq ?_
    obtain ⟨⟨r,hr⟩,k⟩ := i
    rcases show r = .ordinary 2 ∨ r = .ordinary 0 ∨ r = .ordinary 1 ∨ r = .alternating 0
      from hs hr with rfl|rfl|rfl|rfl
    · exact (fifth_depth k).symm
    · change Fin 2 at k
      fin_cases k <;> simp [jetLength,Label.depth,Label.homogeneous,Label.order,Label.correction,Label.exponent]
    · change (Label.ordinary 1).order = (Label.ordinary 1).depth k
      rw [Label.depth,if_neg]
      change ¬ k.val < 1
      exact fun hk => h0 ⟨rfl,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)⟩
    · change Fin 1 at k
      fin_cases k
      simp [jetLength,Label.depth,Label.homogeneous,Label.order,Label.correction,Label.exponent]

/-- Relative lengths of the actual successive derivative fields, in any
order, including interleaved rows of different labels. -/
theorem relative_lengths (hs : s ⊆ labels) (ord : CompanionIndex s → ℕ)
    (hi : Function.Injective ord) (i : CompanionIndex s) :
    relativeDepth ord i = jetLength i := by
  classical
  let : Fintype s := (labels_finite.subset hs).fintype
  have he : (∑ i : CompanionIndex s, relativeDepth ord i) = ∑ i : CompanionIndex s, jetLength i := by
    have h := ((relativeDepth_increments ord).total hi).symm.trans (trdeg hs)
    exact_mod_cast h
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => length_bound hs ord i)).mp he i
    (Finset.mem_univ i)

theorem exact_steps (hs : s ⊆ labels) (ord : CompanionIndex s → ℕ)
    (hi : Function.Injective ord) :
    Increments K derivatives ord jetLength := by
  rw [← show relativeDepth ord = jetLength from funext (relative_lengths hs ord hi)]
  exact relativeDepth_increments ord

private def index : Fin 4 → labels :=
  ![⟨.ordinary 2,Or.inl rfl⟩,⟨.ordinary 0,Or.inr (Or.inl rfl)⟩,
    ⟨.ordinary 1,Or.inr (Or.inr (Or.inl rfl))⟩,
    ⟨.alternating 0,Or.inr (Or.inr (Or.inr rfl))⟩]

private theorem index_bijective : Function.Bijective index := by
  constructor
  · intro i k h
    have h' := congrArg Subtype.val h
    fin_cases i <;> fin_cases k <;> simp [index] at h' ⊢
  · rintro ⟨r,hr⟩
    rcases show r = .ordinary 2 ∨ r = .ordinary 0 ∨ r = .ordinary 1 ∨ r = .alternating 0
      from hr with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

theorem sum_lengths [Fintype labels] :
    (∑ i : CompanionIndex labels, jetLength i) = 23 := by
  let e : Fin 4 ≃ labels := Equiv.ofBijective index index_bijective
  let d (r : labels) := ∑ k : Fin r.val.width, r.val.depth k
  rw [Fintype.sum_sigma (jetLength (t := labels))]
  change (∑ r, d r) = 23
  rw [← Equiv.sum_comp e d, Fin.sum_univ_four]
  have h₀ : d (e 0) = 12 := by
    change (∑ k : Fin 3, (Label.ordinary 2).depth k) = 12
    rw [Fin.sum_univ_three,fifth_depth,fifth_depth,fifth_depth]
  have h₁ : d (e 1) = 4 := by
    change (∑ k : Fin 2, (Label.ordinary 0).depth k) = 4
    exact (Fin.sum_univ_two (fun k : Fin 2 => (Label.ordinary 0).depth k)).trans (by rfl)
  have h₂ : d (e 2) = 5 := by
    change (∑ k : Fin 2, (Label.ordinary 1).depth k) = 5
    exact (Fin.sum_univ_two (fun k : Fin 2 => (Label.ordinary 1).depth k)).trans (by rfl)
  have h₃ : d (e 3) = 2 := by
    change (∑ k : Fin 1, (Label.alternating 0).depth k) = 2
    exact (Fintype.sum_unique (fun k : Fin 1 => (Label.alternating 0).depth k)).trans (by decide)
  rw [h₀,h₁,h₂,h₃]

theorem twenty_three_jet_basis :
    IsTranscendenceBasis K (jetTuple labels) ∧
    IntermediateField.adjoin K (Set.range (jetTuple labels)) = ⊤ ∧
    Algebra.trdeg K (jetField labels) = 23 := by
  classical
  let : Fintype labels := labels_finite.fintype
  refine ⟨basis (Set.Subset.refl _),generates (Set.Subset.refl _),?_⟩
  rw [trdeg (Set.Subset.refl labels),sum_lengths]
  norm_num

end
end BinomialPowerSums.JetExtension
