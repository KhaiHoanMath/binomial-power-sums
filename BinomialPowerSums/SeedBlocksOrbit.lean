import BinomialPowerSums.SeedBlocksAtoms

/-!
# The permutation action on the simple summands

All the simple summands are translates of each other. Their number
divides the degree, and their common dimension exceeds the exponent
of the isolating power.
-/

namespace BinomialPowerSums.UnipotentOrbit

open Module
noncomputable section
set_option maxHeartbeats 600000
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {G : Subgroup (V ≃ₗ[ℂ] V)} {m : ℕ} {W : Submodule ℂ V}

omit [FiniteDimensional ℂ V] in
private theorem stable_sum (s : Finset (Submodule ℂ V)) (hs : ∀ T ∈ s, Atom G T) :
    Stable G (s.sup id) := by
  induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty]
      intro g hg hu x hx
      rw [Submodule.mem_bot] at hx; rw [hx,map_zero]; exact Submodule.zero_mem _
    | @insert T s ht ih =>
      rw [Finset.sup_insert]
      intro g hg hu x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
      exact Submodule.mem_sup.mpr ⟨_,(hs T (by simp)).stable g hg hu a ha,
        _,ih (fun U hU => hs U (Finset.mem_insert_of_mem hU)) g hg hu b hb,(map_add g a b).symm⟩

omit [FiniteDimensional ℂ V] in
theorem TopPower.separate (hp : TopPower G m) (hir : GroupIrreducible G) (h : Atom G W)
    (s : Finset (Submodule ℂ V)) (hs : ∀ T ∈ s, Atom G T) (hw : W ∉ s) :
    Disjoint W (s.sup id) := by
  obtain ⟨g,hg,u,hu,hn,x,hx,hm,hk⟩ := hp.active hir h
  let f := ((u.toLinearMap - 1 : End ℂ V)^m).comp g.toLinearMap
  have hle : s.sup id ≤ LinearMap.ker f := by
    refine Finset.sup_le ?_
    intro T ht y hy
    exact hk T (hs T ht) (by rintro rfl; contradiction) y hy
  have hstable := stable_sum s hs
  apply disjoint_iff.mpr
  by_contra hh
  have he := h.minimal (W ⊓ s.sup id)
    (fun g hg hu x hx => ⟨h.stable g hg hu x hx.1,hstable g hg hu x hx.2⟩) inf_le_left hh
  exact hm (hle (inf_eq_left.mp he hx))

theorem TopPower.finrank_sum (hp : TopPower G m) (hir : GroupIrreducible G)
    (s : Finset (Submodule ℂ V)) (hs : ∀ T ∈ s, Atom G T) :
    finrank ℂ ↥(s.sup id) = ∑ T ∈ s, finrank ℂ T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert T s ht ih =>
    have hs' : ∀ U ∈ s, Atom G U := fun U hU => hs U (Finset.mem_insert_of_mem hU)
    have hd := hp.separate hir (hs T (by simp)) s hs' ht
    have he := Submodule.finrank_sup_add_finrank_inf_eq T (s.sup id)
    rw [hd.eq_bot,finrank_bot,add_zero] at he
    rw [Finset.sup_insert,Finset.sum_insert ht,← ih hs',id_eq,he]

theorem TopPower.finite (hp : TopPower G m) (hir : GroupIrreducible G) :
    {T : Submodule ℂ V | Atom G T}.Finite := by
  by_contra h
  obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq h (finrank ℂ V + 1)
  have hm : ∑ _T ∈ s, 1 ≤ ∑ T ∈ s, finrank ℂ T :=
    Finset.sum_le_sum (fun T ht => (Nat.zero_le m).trans_lt (hp.dimension hir (hs ht)))
  rw [Finset.sum_const,smul_eq_mul,mul_one,hc,← hp.finrank_sum hir s (fun _ ht => hs ht)] at hm
  exact (Nat.not_succ_le_self _) (hm.trans (s.sup id).finrank_le)

/-- The simple summands are the full orbit of any one of them. -/
theorem TopPower.transitive (hp : TopPower G m) (hir : GroupIrreducible G)
    (h : Atom G W) {T : Submodule ℂ V} (ht : Atom G T) :
    ∃ g ∈ G, W.map g.toLinearMap = T := by
  classical
  let s := (hp.finite hir).toFinset.erase T
  by_contra! hn
  have he : s.sup id = ⊤ := by
    apply translate_spans G hir W h.nz
    intro g hg
    have hm : W.map g.toLinearMap ∈ s :=
      Finset.mem_erase.mpr ⟨hn g hg,((hp.finite hir).mem_toFinset).mpr (h.map hg)⟩
    exact Finset.le_sup (f := id) hm
  have hd := hp.separate hir ht s
    (fun _ hm => ((hp.finite hir).mem_toFinset).mp (Finset.mem_erase.mp hm).2) (Finset.notMem_erase _ _)
  rw [he,disjoint_iff,inf_top_eq] at hd
  exact ht.nz hd

theorem TopPower.partition (hp : TopPower G m) (hir : GroupIrreducible G)
    (h : Atom G W) (s : Finset (Submodule ℂ V)) (hs : ∀ T, T ∈ s ↔ Atom G T) :
    s.sup id = ⊤ ∧ s.card * finrank ℂ W = finrank ℂ V := by
  have he : s.sup id = ⊤ := by
    apply translate_spans G hir W h.nz
    intro g hg
    exact Finset.le_sup (f := id) ((hs _).mpr (h.map hg))
  refine ⟨he,?_⟩
  have ha := hp.finrank_sum hir s (fun T ht => (hs T).mp ht)
  rw [he,finrank_top] at ha
  rw [ha]
  have hq : ∀ T ∈ s, finrank ℂ T = finrank ℂ W := by
    intro T ht
    obtain ⟨g,_,rfl⟩ := hp.transitive hir h ((hs T).mp ht)
    exact g.finrank_map_eq W
  simp only [Finset.sum_congr rfl hq,Finset.sum_const,smul_eq_mul]

theorem TopPower.complement (hp : TopPower G m) (hir : GroupIrreducible G) (h : Atom G W) :
    ∃ U : Submodule ℂ V, Stable G U ∧ IsCompl W U ∧ ∀ T, Atom G T → T ≠ W → T ≤ U := by
  classical
  let s := (hp.finite hir).toFinset.erase W
  have hs : ∀ T ∈ s, Atom G T :=
    fun _ hm => ((hp.finite hir).mem_toFinset).mp (Finset.mem_erase.mp hm).2
  refine ⟨s.sup id,?_,⟨hp.separate hir h s hs (Finset.notMem_erase _ _),?_⟩,?_⟩
  · exact stable_sum s hs
  · have he := (hp.partition hir h (hp.finite hir).toFinset
      (fun T => Set.Finite.mem_toFinset _)).1
    rw [← Finset.insert_erase (((hp.finite hir).mem_toFinset).mpr
      (show W ∈ {T | Atom G T} from h)),Finset.sup_insert] at he
    exact codisjoint_iff.mpr he
  · intro T ht hne
    exact Finset.le_sup (f := id) (show T ∈ s from
      Finset.mem_erase.mpr ⟨hne,((hp.finite hir).mem_toFinset).mpr ht⟩)

end
end BinomialPowerSums.UnipotentOrbit
