import BinomialPowerSums.SeedJordanSummands

/-!
# Irreducibility under unipotent elements

Suppose the unipotents and elements with one-dimensional variation
together act irreducibly, and some unipotent acts nontrivially.
A minimal subspace stable under the unipotents has dimension at least
two. It therefore meets each of its translates by a rank-one variation,
and the two subspaces must agree.
-/

namespace BinomialPowerSums.UnipotentOrbit

open Module
noncomputable section
set_option maxHeartbeats 550000

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (G : Subgroup (V ≃ₗ[ℂ] V))

/-- Irreducibility tested only on unipotents and maps of variation rank one. -/
def MixedIrreducible : Prop :=
  ∀ W : Submodule ℂ V, Stable G W →
    (∀ g ∈ G, (∃ v : V, v ≠ 0 ∧ ∀ x, ∃ c : ℂ, g x - x = c • v) →
      ∀ x ∈ W, g x ∈ W) → W = ⊥ ∨ W = ⊤

theorem mixed_of_generators (hir : GroupIrreducible G) [FiniteDimensional ℂ V]
    (hgen : G ≤ Subgroup.closure {g ∈ G | Unipotent g ∨
      ∃ v : V, v ≠ 0 ∧ ∀ x, ∃ c : ℂ, g x - x = c • v}) : MixedIrreducible G := by
  intro W hW hv
  apply hir W
  intro g hg
  have hgg := hgen hg
  clear hg
  induction hgg using Subgroup.closure_induction with
  | mem u hu => exact hu.2.elim (hW _ hu.1) (hv _ hu.1)
  | one => exact fun _ hx => hx
  | mul g k _ _ hg hk => exact fun x hx => hg _ (hk x hx)
  | inv g _ hg =>
    have he : W.map g.toLinearMap = W := Submodule.eq_of_le_of_finrank_le
      (Submodule.map_le_iff_le_comap.mpr hg) (g.finrank_map_eq W).ge
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp (he.symm ▸ hx : x ∈ W.map g.toLinearMap)
    change g.symm (g y) ∈ W
    rwa [g.symm_apply_apply]

variable [FiniteDimensional ℂ V]

theorem of_mixed (hir : MixedIrreducible G) {u : V ≃ₗ[ℂ] V}
    (hu : u ∈ G) (hun : Unipotent u) (hne : u ≠ 1) : Irreducible G := by
  classical
  intro S hS
  by_cases hs : S = ⊥
  · exact Or.inl hs
  right
  let P (d : ℕ) := ∃ W : Submodule ℂ V, W ≤ S ∧ W ≠ ⊥ ∧ Stable G W ∧ finrank ℂ W = d
  have hp : ∃ d, P d := ⟨_,S,le_rfl,hs,hS,rfl⟩
  obtain ⟨W,hws,hw0,hw,hd⟩ := Nat.find_spec hp
  have hgroup : GroupIrreducible G :=
    fun T ht => hir T (fun g hg _ => ht g hg) (fun g hg _ => ht g hg)
  have hbig : 1 < finrank ℂ W := by
    by_contra! hle
    have he : (u.toLinearMap - 1 : End ℂ V)^finrank ℂ W = 0 := by
      apply LinearMap.ker_eq_top.mp
      apply translate_spans G hgroup W hw0
      intro g hg
      have hm := stable_killed G hu hun (translated G hg hw)
      rwa [g.finrank_map_eq] at hm
    have hh := pow_eq_zero_of_le hle he
    rw [pow_one,sub_eq_zero] at hh
    exact hne (LinearEquiv.ext fun x => DFunLike.congr_fun hh x)
  suffices W = ⊤ from top_unique (this.ge.trans hws)
  refine (hir W hw ?_).resolve_left hw0
  rintro g hg ⟨v,hv,hline⟩
  let A := W.map g.toLinearMap
  have hi : W ⊓ A ≠ ⊥ := by
    intro hz
    have hin : W ⊔ A ≤ W ⊔ ℂ ∙ v := by
      refine sup_le le_sup_left ?_
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨c,hc⟩ := hline x
      exact Submodule.mem_sup.mpr
        ⟨x,hx,_,Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩,add_sub_cancel _ _⟩
    have hl := Submodule.finrank_mono hin
    have hr := Submodule.finrank_sup_add_finrank_inf_eq W A
    have hr' := Submodule.finrank_sup_add_finrank_inf_eq W (ℂ ∙ v)
    rw [hz,finrank_bot,show finrank ℂ A = _ from g.finrank_map_eq W] at hr
    rw [finrank_span_singleton hv] at hr'
    omega
  have hst : Stable G (W ⊓ A) := fun k hk hkn x hx =>
    ⟨hw k hk hkn x hx.1,translated G hg hw k hk hkn x hx.2⟩
  have hmin : finrank ℂ W ≤ finrank ℂ ↥(W ⊓ A) := by
    rw [hd]
    exact Nat.find_min' hp ⟨_,inf_le_left.trans hws,hi,hst,rfl⟩
  have he : W ⊓ A = A := Submodule.eq_of_le_of_finrank_le inf_le_right
    ((g.finrank_map_eq W).le.trans hmin)
  exact Submodule.map_le_iff_le_comap.mp (show A ≤ W from he ▸ inf_le_left)

end
end BinomialPowerSums.UnipotentOrbit
