import BinomialPowerSums.SeedGaloisLargeBlock

/-!
# A divisibility obstruction to imprimitivity

If the unipotents of an irreducible linear group act reducibly, there
exists a proper nonzero summand stable under the unipotents. Its dimension
divides the degree and bounds the length of every unipotent Jordan block.
The argument maximizes a disjoint sum of translates of a minimal subspace.
-/

namespace BinomialPowerSums.UnipotentOrbit

open Module
noncomputable section
set_option maxHeartbeats 700000

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (G : Subgroup (V ≃ₗ[ℂ] V))

omit [FiniteDimensional ℂ V] in
private theorem stable_sup {W T : Submodule ℂ V} (hw : Stable G W) (ht : Stable G T) :
    Stable G (W ⊔ T) := by
  intro g hg hu x hx
  obtain ⟨w,hw',t,ht',rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,hw g hg hu w hw',_,ht g hg hu t ht',(map_add g w t).symm⟩

/-- Nilpotence on a stable subspace is bounded by its dimension. -/
theorem stable_killed {u : V ≃ₗ[ℂ] V} (hg : u ∈ G) (hu : Unipotent u)
    {W : Submodule ℂ V} (hw : Stable G W) :
    W ≤ LinearMap.ker ((u.toLinearMap - 1 : End ℂ V)^finrank ℂ W) := by
  let N : End ℂ V := u.toLinearMap - 1
  let R : End ℂ W := N.restrict (fun x hx => Submodule.sub_mem _ (hw u hg hu x hx) hx)
  have he (x : W) (k : ℕ) : ((R^k) x).val = (N^k) x.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',End.mul_apply,pow_succ',End.mul_apply,← ih]
      rfl
  obtain ⟨k,hk⟩ := hu
  intro x hx
  let y : W := ⟨x,hx⟩
  have hm : y ∈ LinearMap.ker (R^k) :=
    LinearMap.mem_ker.mpr (Subtype.ext ((he y k).trans (by rw [show N^k = 0 from hk]; rfl)))
  have hz := LinearMap.mem_ker.mp (End.ker_pow_le_ker_pow_finrank R k hm)
  exact LinearMap.mem_ker.mpr ((he y _).symm.trans (by rw [hz]; rfl))

omit [FiniteDimensional ℂ V] in
/-- In an irreducible representation every nonzero subspace has spanning translates. -/
theorem translate_spans (hir : GroupIrreducible G)
    (W : Submodule ℂ V) (hw : W ≠ ⊥) (T : Submodule ℂ V)
    (ht : ∀ g ∈ G, W.map g.toLinearMap ≤ T) : T = ⊤ := by
  let S := {x : V | ∃ g ∈ G, ∃ y ∈ W, g y = x}
  have he : Submodule.span ℂ S ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,y,hy,rfl⟩
    exact ht _ hg (Submodule.mem_map.mpr ⟨_,hy,rfl⟩)
  have hs : Submodule.span ℂ S ≠ ⊥ := by
    intro hz
    apply hw
    apply le_bot_iff.mp
    rw [← hz]
    exact fun x hx => Submodule.subset_span ⟨1,G.one_mem,x,hx,rfl⟩
  apply top_unique
  refine le_trans ((hir _ ?_).resolve_left hs).ge he
  intro g hg
  change Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap g.toLinearMap
  apply Submodule.map_le_iff_le_comap.mp
  rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨k,hk,y,hy,rfl⟩,rfl⟩
  exact ⟨g*k,G.mul_mem hg hk,y,hy,rfl⟩

/-- A minimal summand and a complementary subspace, both stable under
every unipotent element. -/
theorem proper_summand (hir : GroupIrreducible G) (hred : ¬ Irreducible G) :
    ∃ W T : Submodule ℂ V, Stable G W ∧ Stable G T ∧ IsCompl W T ∧
      finrank ℂ W ∣ finrank ℂ V ∧ finrank ℂ W < finrank ℂ V ∧
      ∀ u ∈ G, Unipotent u → (u.toLinearMap - 1 : End ℂ V)^finrank ℂ W = 0 := by
  classical
  unfold Irreducible at hred
  push Not at hred
  obtain ⟨S,hS,hs,hs'⟩ := hred
  let P (d : ℕ) := ∃ W : Submodule ℂ V, W ≠ ⊥ ∧ Stable G W ∧ finrank ℂ W = d
  have hp : ∃ d, P d := ⟨_,S,hs,hS,rfl⟩
  obtain ⟨W,hw,hw',hd⟩ := Nat.find_spec hp
  let d := finrank ℂ W
  have hm (A : Submodule ℂ V) (ha : A ≠ ⊥) (ha' : Stable G A) : d ≤ finrank ℂ A :=
    hd.le.trans (Nat.find_min' hp ⟨_,ha,ha',rfl⟩)
  have hdpos : 0 < d := by
    simpa only [finrank_bot] using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hw)
  let Q (m : ℕ) := ∃ T : Submodule ℂ V, Stable G T ∧ Disjoint W T ∧ d ∣ m ∧ finrank ℂ T = m
  have hq : Q 0 := ⟨⊥,by intro g _ _ x hx; simp_all only [Submodule.mem_bot,map_zero],
    disjoint_bot_right,dvd_zero _,finrank_bot _ _⟩
  obtain ⟨T,ht,ht',hdv,htd⟩ := Nat.findGreatest_spec (Nat.zero_le (finrank ℂ V)) hq
  have htop : W ⊔ T = ⊤ := by
    apply translate_spans G hir W hw
    intro g hg
    let A := W.map g.toLinearMap
    have ha : Stable G A := translated G hg hw'
    have had : finrank ℂ A = d := g.finrank_map_eq W
    by_contra hle
    have hdis : Disjoint (W ⊔ T) A := by
      apply disjoint_iff.mpr
      by_contra hne
      have hi := hm ((W ⊔ T) ⊓ A) hne (fun k hk hu x hx =>
        ⟨stable_sup G hw' ht k hk hu x hx.1,ha k hk hu x hx.2⟩)
      have he : (W ⊔ T) ⊓ A = A :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (had.le.trans hi)
      exact hle (inf_eq_right.mp he)
    have he := Submodule.finrank_sup_add_finrank_inf_eq T A
    rw [(hdis.mono_left le_sup_right).eq_bot,finrank_bot,add_zero,had,htd] at he
    exact Nat.findGreatest_is_greatest (P := Q) (by rw [he]; omega)
      (T ⊔ A).finrank_le ⟨_,stable_sup G ht ha,
      ht'.disjoint_sup_right_of_disjoint_sup_left hdis,he.symm ▸ dvd_add hdv dvd_rfl,rfl⟩
  refine ⟨W,T,hw',ht,⟨ht',codisjoint_iff.mpr htop⟩,?_,?_,?_⟩
  · have he := Submodule.finrank_sup_add_finrank_inf_eq W T
    rw [htop,ht'.eq_bot,finrank_bot,add_zero,finrank_top,htd] at he
    rw [he]
    exact dvd_add dvd_rfl hdv
  · have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hs')
    rw [finrank_top] at hl
    exact lt_of_le_of_lt (hm _ hs hS) hl
  · intro u hg hu
    apply LinearMap.ker_eq_top.mp
    apply translate_spans G hir W hw
    intro g hg'
    have he := stable_killed G hg hu (translated G hg' hw')
    rwa [g.finrank_map_eq] at he

end
end BinomialPowerSums.UnipotentOrbit
