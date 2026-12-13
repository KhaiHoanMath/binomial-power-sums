import BinomialPowerSums.TripleBasis

/-! # Exact relative degrees for every subcollection of the two cubics and quartic

Restrict the independent eleven jets to the selected labels. They provide
a lower bound on the total degree. The individual upper bounds sum to that
same number, so each relative degree has its specified value, independently
of the ordering of the rows.
-/

namespace BinomialPowerSums.QuarticJet.Triple

open CompanionJets Companions
open scoped LaurentSeries RatFunc
noncomputable section

variable {s : Set Label}

private def embed (hs : s ⊆ triple) (z : JetIndex s) : JetIndex triple :=
  ⟨⟨⟨z.1.1.val, hs z.1.1.property⟩, z.1.2⟩, z.2⟩

private theorem embed_injective (hs : s ⊆ triple) : Function.Injective (embed hs) := by
  rintro ⟨⟨⟨f,hf⟩,j⟩,k⟩ ⟨⟨⟨g,hg⟩,l⟩,n⟩ h
  have he : f = g := congrArg (fun z ↦ z.1.1.val) h
  subst g
  have hj : j.val = l.val := congrArg (fun z ↦ z.1.2.val) h
  have hj' := Fin.ext hj
  subst l
  have hk : k.val = n.val := congrArg (fun z ↦ z.2.val) h
  rw [Fin.ext hk]

theorem independent_of_subset (hi : AlgebraicIndependent K eleven) (hs : s ⊆ triple) :
    AlgebraicIndependent K (jetTuple s) := by
  have hb := (of_independent hi).1
  apply AlgebraicIndependent.of_comp (jetField s).val
  exact (hb.1.map' (f := (jetField triple).val) (jetField triple).val.injective).comp
    (embed hs) (embed_injective hs)

theorem length_bound (hs : s ⊆ triple) (ord : CompanionIndex s → ℕ) (i : CompanionIndex s) :
    relativeDepth ord i ≤ jetLength i := by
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
      exact seed_trdeg_le _
    exact_mod_cast hm
  · refine (relativeDepth_le ord i).trans_eq ?_
    obtain ⟨⟨r,hr⟩,k⟩ := i
    rcases show r = .ordinary 0 ∨ r = .ordinary 1 ∨ r = .alternating 0 from hs hr with
      rfl|rfl|rfl
    · change Fin 2 at k
      fin_cases k <;> simp [jetLength,Label.depth,Label.homogeneous,Label.order,Label.correction,Label.exponent]
    · change (Label.ordinary 1).order = (Label.ordinary 1).depth k
      rw [Label.depth,if_neg]
      change ¬ k.val < 1
      exact fun hk ↦ h0 ⟨rfl,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)⟩
    · change Fin 1 at k
      fin_cases k
      simp [jetLength,Label.depth,Label.homogeneous,Label.order,Label.correction,Label.exponent]

/-- All relative degrees, for any ordering of any subcollection. -/
theorem lengths_of_subset (hi : AlgebraicIndependent K eleven) (hs : s ⊆ triple)
    (ord : CompanionIndex s → ℕ) (hinj : Function.Injective ord) (i : CompanionIndex s) :
    relativeDepth ord i = jetLength i := by
  classical
  let : Fintype s := ((show triple.Finite by simp [triple]).subset hs).fintype
  have he : (∑ i : CompanionIndex s, relativeDepth ord i) = ∑ i : CompanionIndex s, jetLength i := by
    refine le_antisymm (Finset.sum_le_sum fun i _ ↦ length_bound hs ord i) ?_
    have h := (independent_of_subset hi hs).cardinalMk_le_trdeg.trans_eq
      ((relativeDepth_increments ord).total hinj)
    rw [Cardinal.mk_fintype,Fintype.card_sigma] at h
    simp only [Fintype.card_fin] at h
    exact_mod_cast h
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ length_bound hs ord i)).mp he i (Finset.mem_univ i)

theorem lengths (hi : AlgebraicIndependent K eleven)
    (ord : CompanionIndex triple → ℕ) (hinj : Function.Injective ord) (i : CompanionIndex triple) :
    relativeDepth ord i = jetLength i :=
  lengths_of_subset hi (Set.Subset.refl triple) ord hinj i

theorem basis_of_subset (hi : AlgebraicIndependent K eleven) (hs : s ⊆ triple) :
    IsTranscendenceBasis K (jetTuple s) := by
  have hb := enumerated_basis s
  rw [show relativeDepth (enumeration (t := s)) = jetLength from
    funext (lengths_of_subset hi hs _ (enumeration_injective _))] at hb
  exact hb

theorem trdeg_of_subset (hi : AlgebraicIndependent K eleven) (hs : s ⊆ triple) [Fintype s] :
    Algebra.trdeg K (jetField s) = ↑(∑ i : CompanionIndex s, jetLength i) := by
  rw [← (basis_of_subset hi hs).cardinalMk_eq_trdeg,Cardinal.mk_fintype,Fintype.card_sigma]
  simp only [Fintype.card_fin]

end
end BinomialPowerSums.QuarticJet.Triple
