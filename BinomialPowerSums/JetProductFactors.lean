import BinomialPowerSums.JetProductFixed

/-!
# Independently supported actions on finitely many factors

Each factor admits an action fixing the others. Its invariants on that
factor are just the base. This implies the analogous assertion for
every subcollection, and gives the relative fixed fields needed for
the descent of primitives.
-/

namespace BinomialPowerSums.JetProduct

noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 6000

variable {K S : Type} [Field K] [Field S] [Algebra K S]


variable {I : Type} {A : I → IntermediateField K S}
  {H : I → Set (S ≃ₐ[K] S)}

def join (A : I → IntermediateField K S) (t : Set I) :=
  IntermediateField.adjoin K {x : S | ∃ i ∈ t, x ∈ A i}

theorem le_join {t : Set I} {i : I} (hi : i ∈ t) :
    A i ≤ join A t := fun _ hx => IntermediateField.subset_adjoin K _ ⟨i,hi,hx⟩

theorem join_insert (i : I) (t : Set I) :
    join A (insert i t) = A i ⊔ join A t := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨j,hj,hx⟩
    rcases hj with rfl | hj
    · exact (show A _ ≤ _ from le_sup_left) hx
    · exact (show join A t ≤ _ from le_sup_right) ((le_join (A:=A) hj) hx)
  · refine sup_le (le_join (mem_insert _ _)) ?_
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨j,hj,hx⟩
    exact (le_join (A:=A) (mem_insert_of_mem _ hj)) hx

theorem join_agree {t : Set I} (u v : S ≃ₐ[K] S)
    (h : ∀ i ∈ t, ∀ x ∈ A i, u x = v x) (x : S) (hx : x ∈ join A t) : u x = v x := by
  unfold join at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,hi,ha⟩ := hx
    exact h i hi _ ha
  | algebraMap a => rw [u.commutes,v.commutes]
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy]
  | mul _ _ _ _ hx hy => rw [map_mul,map_mul,hx,hy]
  | inv _ _ hx => rw [map_inv₀,map_inv₀,hx]

structure Separated (A : I → IntermediateField K S)
    (H : I → Set (S ≃ₐ[K] S)) : Prop where
  action : ∀ i, Acts (A i) (H i)
  support : ∀ i j, i ≠ j → Fixes (H i) (A j)

namespace Separated

variable (h : Separated A H)
include h

theorem outside {t : Set I} {i : I} (hi : i ∉ t) : Fixes (H i) (join A t) := by
  intro g hg x hx
  exact join_agree g 1 (fun j hj => h.support i j (by rintro rfl; contradiction) g hg) x hx

theorem commute {i j : I} (hne : i ≠ j) {g τ : S ≃ₐ[K] S} (hg : g ∈ H i) (hτ : τ ∈ H j)
    (x : S) (hx : x ∈ join A univ) : g (τ x) = τ (g x) := by
  refine join_agree (g*τ) (τ*g) ?_ x hx
  intro k _ z hz
  change g (τ z) = τ (g z)
  by_cases hi : i = k
  · subst k
    rw [h.support j i hne.symm _ hτ _ hz,
      h.support j i hne.symm _ hτ _ (((h.action i).stable _ hg _).mpr hz)]
  by_cases hj : j = k
  · subst k
    rw [h.support i j hne _ hg _ hz,
      h.support i j hne _ hg _ (((h.action j).stable _ hτ _).mpr hz)]
  rw [h.support i k hi _ hg _ hz,h.support j k hj _ hτ _ hz,h.support i k hi _ hg _ hz]

theorem eliminate (t : Set I) (ht : t.Finite) (u : Set I) (x : S)
    (hx : x ∈ join A (t ∪ u))
    (hf : ∀ i ∈ t, ∀ g ∈ H i, g x = x) : x ∈ join A u := by
  induction t, ht using Set.Finite.induction_on with
  | empty => simpa using hx
  | @insert i s hi hs ih =>
    rw [insert_union,join_insert] at hx
    apply ih _ (fun j hj => hf j (mem_insert_of_mem _ hj))
    by_cases hu : i ∈ u
    · have hh : A i ≤ join A (s ∪ u) := le_join (mem_union_right _ hu)
      exact (show A i ⊔ join A (s ∪ u) ≤ join A (s ∪ u) from sup_le hh le_rfl) hx
    exact (h.action i).remove (h.outside (by simp [hi,hu])) hx (hf i (mem_insert _ _))

theorem only [Finite I] (i : I) (x : S) (hx : x ∈ join A univ)
    (hf : ∀ j, j ≠ i → ∀ g ∈ H j, g x = x) : x ∈ A i := by
  have hle : join A {i} ≤ A i := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,hj,hj'⟩
    rwa [Set.mem_singleton_iff.mp hj] at hj'
  exact hle (h.eliminate {i}ᶜ (Set.toFinite _) {i} x (by rw [Set.compl_union_self]; exact hx) (fun j hj => hf j hj))


omit h in
private theorem stable_join {t : Set I} {g : S ≃ₐ[K] S}
    (hs : ∀ i ∈ t, ∀ x ∈ A i, g x ∈ A i) (x : S) (hx : x ∈ join A t) :
    g x ∈ join A t := by
  unfold join at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i,hi,hx⟩ := hy
    exact (le_join (A:=A) hi) (hs i hi _ hx)
  | algebraMap a => rw [g.commutes]; exact (join A t).algebraMap_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact (join A t).add_mem ha hb
  | mul _ _ _ _ ha hb => rw [map_mul]; exact (join A t).mul_mem ha hb
  | inv _ _ ha => rw [map_inv₀]; exact (join A t).inv_mem ha

theorem group [Finite I] (t : Set I) :
    Acts (join A t) {g | ∃ i ∈ t, g ∈ H i} := by
  constructor
  · rintro g ⟨i,_,hg⟩ x
    have hr (j) (y : S) : g y ∈ A j ↔ y ∈ A j := by
      by_cases hji : i = j
      · subst j; exact (h.action i).stable _ hg _
      constructor
      · intro hm
        have e := g.injective (h.support i j hji _ hg _ hm)
        rwa [e] at hm
      · intro hm
        rwa [h.support i j hji _ hg _ hm]
    refine ⟨fun hx => ?_,stable_join (g:=g) (fun j _ y => (hr j y).mpr) x⟩
    have hinv (j) (_ : j ∈ t) (y : S) (hy : y ∈ A j) : g.symm y ∈ A j :=
      (hr j _).mp (by rwa [g.apply_symm_apply])
    simpa using stable_join hinv _ hx
  · intro x hx hfix
    have hz : x ∈ join A ∅ := h.eliminate t (Set.toFinite _) ∅ x
      (by simpa) (fun i hi g hg => hfix g ⟨i,hi,hg⟩)
    have ht : join A ∅ ≤ ⊥ := IntermediateField.adjoin_le_iff.mpr (by simp)
    obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp (ht hz)
    exact ⟨c,hc.symm⟩

theorem independent [Finite I] {J : Type} (i : I) (x : J → S)
    (hx : ∀ j, x j ∈ A i) (hi : AlgebraicIndependent K x) :
    AlgebraicIndependent (join A {i}ᶜ) x := by
  apply (h.group {i}ᶜ).independent _ hi
  rintro g ⟨j,hj,hg⟩ k
  exact h.support j i hj _ hg _ (hx k)

end Separated
end
end BinomialPowerSums.JetProduct
