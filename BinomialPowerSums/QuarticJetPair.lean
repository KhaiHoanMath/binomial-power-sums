import BinomialPowerSums.QuarticJetAnalytic

/-! # Seven prescribed jets for the ordinary quartic and alternating cubic

The two alternating cubic jets remain independent over the whole
quartic field. Consequently all upper bounds are sharp in any ordering
of the three rows. This identifies the precise initial derivatives
from Theorem 12.1 and their simultaneous transcendence degree.
-/

namespace BinomialPowerSums.QuarticJet.Pair

open CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

abbrev family : Set Label := {Label.ordinary 1, Label.alternating 0}
abbrev alt (n : ℕ) := (alternating 3 n : ℚ)

theorem seven_independent : AlgebraicIndependent K
    (Sum.elim (fun i : Fin 2 ↦ jet alt i.val) ![f,t,j,v,h]) := by
  apply five_independent.sumElim_of_tower (S := jetField labels) _ dixon_over_quartic
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨_,coordinates_mem i⟩,rfl⟩

private theorem field_inclusion : jetField labels ≤ jetField family := by
  apply IntermediateField.adjoin.mono
  rintro _ ⟨⟨r,i⟩,_,k,rfl⟩
  exact ⟨⟨⟨r.val,Or.inl r.property⟩,i⟩,Set.mem_univ _,k,rfl⟩

theorem trdeg_lower : 7 ≤ Algebra.trdeg K (jetField family) := by
  let y := Sum.elim (fun i : Fin 2 ↦ jet alt i.val) ![f,t,j,v,h]
  have hm : ∀ i, y i ∈ jetField family := by
    rintro (i|i)
    · change jet alt i.val ∈ jetField family
      rw [show alt = alternatingCompanion 3 0 by ext n; simp [alt]]
      exact IntermediateField.subset_adjoin _ _
        ⟨⟨⟨Label.alternating 0,Or.inr rfl⟩,⟨0,by decide⟩⟩,Set.mem_univ _,i.val,rfl⟩
    · exact field_inclusion (coordinates_mem i)
  let z (i : Fin 2 ⊕ Fin 5) : jetField family := ⟨y i,hm i⟩
  have hi : AlgebraicIndependent K z :=
    AlgebraicIndependent.of_comp (jetField family).val seven_independent
  simpa using hi.cardinalMk_le_trdeg

theorem length_bound (ord : CompanionIndex family → ℕ) (i : CompanionIndex family) :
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
    rcases show r = .ordinary 1 ∨ r = .alternating 0 from hr with rfl|rfl
    · change (Label.ordinary 1).order = (Label.ordinary 1).depth k
      rw [Label.depth,if_neg]
      change ¬ k.val < 1
      exact fun hk ↦ h0 ⟨rfl,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)⟩
    · change Fin 1 at k
      fin_cases k
      simp [jetLength,Label.depth,Label.homogeneous,Label.order,Label.correction,Label.exponent]

private def index : Bool → family
  | false => ⟨.ordinary 1,Or.inl rfl⟩
  | true => ⟨.alternating 0,Or.inr rfl⟩

private theorem index_bijective : Function.Bijective index := by
  constructor
  · intro i k h
    have h' := congrArg Subtype.val h
    cases i <;> cases k <;> simp [index] at h' ⊢
  · rintro ⟨r,hr⟩
    rcases show r = .ordinary 1 ∨ r = .alternating 0 from hr with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

theorem sum_lengths [Fintype family] : (∑ i : CompanionIndex family, jetLength i) = 7 := by
  let e : Bool ≃ family := Equiv.ofBijective index index_bijective
  let d (r : family) := ∑ k : Fin r.val.width, r.val.depth k
  rw [Fintype.sum_sigma (jetLength (t := family))]
  change (∑ r, d r) = 7
  rw [← Equiv.sum_comp e d, Fintype.sum_bool]
  have h₁ : d (e true) = 2 := by
    change (∑ k : Fin 1, (Label.alternating 0).depth k) = 2
    exact (Fintype.sum_unique (fun k : Fin 1 ↦ (Label.alternating 0).depth k)).trans (by decide)
  have h₂ : d (e false) = 5 := by
    change (∑ k : Fin 2, (Label.ordinary 1).depth k) = 5
    exact (Fin.sum_univ_two (fun k : Fin 2 ↦ (Label.ordinary 1).depth k)).trans (by rfl)
  rw [h₁,h₂]

theorem lengths (ord : CompanionIndex family → ℕ) (hinj : Function.Injective ord)
    (i : CompanionIndex family) : relativeDepth ord i = jetLength i := by
  classical
  let : Fintype family := (show family.Finite by simp [family]).fintype
  have hs : (∑ i : CompanionIndex family, relativeDepth ord i) = ∑ i : CompanionIndex family, jetLength i := by
    refine le_antisymm (Finset.sum_le_sum fun i _ ↦ length_bound ord i) ?_
    rw [sum_lengths]
    have h := trdeg_lower.trans_eq ((relativeDepth_increments ord).total hinj)
    exact_mod_cast h
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ length_bound ord i)).mp hs i (Finset.mem_univ i)

theorem transcendence_basis : IsTranscendenceBasis K (jetTuple family) := by
  have hi := enumerated_basis family
  rw [show relativeDepth (enumeration (t := family)) = jetLength from
    funext (lengths _ (enumeration_injective _))] at hi
  exact hi

theorem trdeg : Algebra.trdeg K (jetField family) = 7 := by
  classical
  let : Fintype family := (show family.Finite by simp [family]).fintype
  rw [← transcendence_basis.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_lengths]
  norm_num

end
end BinomialPowerSums.QuarticJet.Pair
