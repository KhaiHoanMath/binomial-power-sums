import BinomialPowerSums.SeedJordanSummands

/-!
# The simple constituents under the unipotent subgroup

Suppose a power of a unipotent variation has rank one. The minimal
nonzero subspaces stable under all unipotents then form a direct sum,
and the original group acts transitively on them. The proof separates
one summand from all the others by a conjugate of the given power.
-/

namespace BinomialPowerSums.UnipotentOrbit

open Module
noncomputable section
set_option maxHeartbeats 600000
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (G : Subgroup (V ≃ₗ[ℂ] V))

/-- A simple constituent under all unipotents. -/
structure Atom (W : Submodule ℂ V) : Prop where
  stable : Stable G W
  nz : W ≠ ⊥
  minimal : ∀ U : Submodule ℂ V, Stable G U → U ≤ W → U ≠ ⊥ → U = W

variable {G} {W U : Submodule ℂ V}

theorem Atom.disjoint (h : Atom G W) (k : Atom G U) (hne : W ≠ U) :
    Disjoint W U := by
  apply disjoint_iff.mpr
  by_contra H
  have hs : Stable G (W ⊓ U) :=
    fun g hg hu x hx => ⟨h.stable g hg hu x hx.1,k.stable g hg hu x hx.2⟩
  exact hne ((h.minimal _ hs inf_le_left H).symm.trans (k.minimal _ hs inf_le_right H))

theorem Atom.map (h : Atom G W) {g : V ≃ₗ[ℂ] V} (hg : g ∈ G) :
    Atom G (W.map g.toLinearMap) := by
  have restore (X : Submodule ℂ V) : (X.map g.toLinearMap).map g.symm.toLinearMap = X := by
    rw [← Submodule.map_comp,show g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id from LinearMap.ext g.symm_apply_apply,Submodule.map_id]
  refine ⟨translated _ hg h.stable,fun hz => h.nz ?_,?_⟩
  · rw [← restore W,hz,Submodule.map_bot]
  intro T ht hl hn
  have hs : Stable G (T.map g.symm.toLinearMap) := translated _ (G.inv_mem hg) ht
  have hv : (T.map g.symm.toLinearMap).map g.toLinearMap = T := by
    rw [← Submodule.map_comp,show g.toLinearMap.comp g.symm.toLinearMap = LinearMap.id from LinearMap.ext g.apply_symm_apply,Submodule.map_id]
  have hle : T.map g.symm.toLinearMap ≤ W := (Submodule.map_mono hl).trans_eq (restore W)
  have he : T.map g.symm.toLinearMap = W := h.minimal _ hs hle (fun hz => hn (by
    rw [← hv,hz,Submodule.map_bot]))
  rw [← hv,he]

theorem Atom.pow_mem (h : Atom G W) {u : V ≃ₗ[ℂ] V} (hu : u ∈ G) (hn : Unipotent u)
    (m : ℕ) (x : V) (hx : x ∈ W) : ((u.toLinearMap - 1 : End ℂ V)^m) x ∈ W := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [pow_succ',End.mul_apply]
    exact W.sub_mem (h.stable u hu hn _ ih) ih

variable [FiniteDimensional ℂ V]

theorem exists_proper_atom (hred : ¬ Irreducible G) :
    ∃ W : Submodule ℂ V, Atom G W ∧ W ≠ ⊤ := by
  classical
  unfold Irreducible at hred
  push Not at hred
  obtain ⟨S,hS,hs,hs'⟩ := hred
  let P (d : ℕ) := ∃ W : Submodule ℂ V, W ≠ ⊥ ∧ Stable G W ∧ finrank ℂ W = d
  have hp : ∃ d, P d := ⟨_,S,hs,hS,rfl⟩
  obtain ⟨W,hw,hw',hd⟩ := Nat.find_spec hp
  refine ⟨W,⟨hw',hw,?_⟩,?_⟩
  · intro T ht hle hn
    exact Submodule.eq_of_le_of_finrank_le hle (hd.le.trans (Nat.find_min' hp ⟨_,hn,ht,rfl⟩))
  intro he
  have hl := hd.le.trans (Nat.find_min' hp ⟨_,hs,hS,rfl⟩)
  rw [he] at hl
  exact hs' (Submodule.eq_of_le_of_finrank_le le_top hl)

/-- Small variations cannot move a simple summand. -/
theorem Atom.small (h : Atom G W) {g : V ≃ₗ[ℂ] V} (hg : g ∈ G)
    (hl : finrank ℂ (LinearMap.range (g.toLinearMap - 1 : End ℂ V)) < finrank ℂ W) :
    W.map g.toLinearMap = W := by
  by_contra hne
  have hd := h.disjoint (h.map hg) (Ne.symm hne)
  let D := LinearMap.range (g.toLinearMap - 1 : End ℂ V)
  have hle : W ⊔ W.map g.toLinearMap ≤ W ⊔ D := by
    refine sup_le le_sup_left ?_
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.mem_sup.mpr ⟨x,hx,_,⟨x,rfl⟩,add_sub_cancel _ _⟩
  have hm := Submodule.finrank_mono hle
  have he := Submodule.finrank_sup_add_finrank_inf_eq W (W.map g.toLinearMap)
  rw [hd.eq_bot,finrank_bot,g.finrank_map_eq] at he
  have ht := Submodule.finrank_sup_add_finrank_inf_eq W D
  change finrank ℂ D < _ at hl
  omega

/-- A top power with nonzero one-dimensional image. -/
structure TopPower (G : Subgroup (V ≃ₗ[ℂ] V)) (m : ℕ) : Prop where
  exists_power : ∃ u ∈ G, Unipotent u ∧
    ∃ v : V, v ≠ 0 ∧ (u.toLinearMap - 1 : End ℂ V)^m ≠ 0 ∧
      ∀ x, ∃ c : ℂ, ((u.toLinearMap - 1 : End ℂ V)^m) x = c • v

variable {m : ℕ}

omit [FiniteDimensional ℂ V] in
theorem TopPower.active (hp : TopPower G m) (hir : GroupIrreducible G) (h : Atom G W) :
    ∃ g ∈ G, ∃ u ∈ G, Unipotent u ∧
      ∃ x ∈ W, ((u.toLinearMap - 1 : End ℂ V)^m) (g x) ≠ 0 ∧
        ∀ T : Submodule ℂ V, Atom G T → T ≠ W →
          ∀ y ∈ T, ((u.toLinearMap - 1 : End ℂ V)^m) (g y) = 0 := by
  obtain ⟨u,hu,hn,v,hv,hne,hline⟩ := hp.exists_power
  let D := (u.toLinearMap - 1 : End ℂ V)^m
  have hmove : ∃ g ∈ G, ∃ x ∈ W, D (g x) ≠ 0 := by
    by_contra! hz
    apply hne
    apply LinearMap.ker_eq_top.mp
    apply translate_spans G hir W h.nz
    rintro g hg _ ⟨x,hx,rfl⟩
    exact hz g hg x hx
  obtain ⟨g,hg,x,hx,hx'⟩ := hmove
  refine ⟨g,hg,u,hu,hn,x,hx,hx',?_⟩
  have hmem {T : Submodule ℂ V} (ht : Atom G T) (y : V) (hy : y ∈ T) (hm : D (g y) ≠ 0) :
      v ∈ T.map g.toLinearMap := by
    have ha := (ht.map hg).pow_mem hu hn m (g y) (Submodule.mem_map.mpr ⟨y,hy,rfl⟩)
    obtain ⟨c,hc⟩ := hline (g y)
    rw [hc] at ha
    exact (Submodule.smul_mem_iff _ (fun h0 : c = 0 => hm (hc.trans (by rw [h0,zero_smul])))).mp ha
  intro T ht hne' y hy
  by_contra hm
  have hdis : T.map g.toLinearMap ≠ W.map g.toLinearMap :=
    fun he => hne' (Submodule.map_injective_of_injective g.injective he)
  exact hv ((Submodule.disjoint_def.mp ((ht.map hg).disjoint (h.map hg) hdis))
    v (hmem ht y hy hm) (hmem h x hx hx'))

theorem TopPower.dimension (hp : TopPower G m) (hir : GroupIrreducible G) (h : Atom G W) :
    m < finrank ℂ W := by
  obtain ⟨g,hg,u,hu,hn,x,hx,hx',_⟩ := hp.active hir h
  by_contra! hle
  have hz := stable_killed G hu hn (h.map hg).stable
  rw [g.finrank_map_eq] at hz
  have he := LinearMap.mem_ker.mp (hz (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
  apply hx'
  rw [← Nat.sub_add_cancel hle,pow_add,End.mul_apply]
  exact (congrArg _ he).trans (map_zero _)

end
end BinomialPowerSums.UnipotentOrbit
