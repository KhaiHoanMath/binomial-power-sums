import BinomialPowerSums.SeedGaloisAvoidance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A long Jordan chain forces irreducibility under the unipotents

Take a nonzero subspace of least dimension invariant under every unipotent.
Its translates span by irreducibility. If a unipotent has a Jordan block
longer than half the dimension, each translate must have more than half
the dimension. They meet nontrivially and so coincide by minimality.
-/

namespace BinomialPowerSums.UnipotentOrbit

open Polynomial Module
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
set_option maxHeartbeats 500000

variable (G : Subgroup (V ≃ₗ[ℂ] V))

def GroupIrreducible : Prop :=
  ∀ W : Submodule ℂ V, (∀ g ∈ G, ∀ x ∈ W, g x ∈ W) → W = ⊥ ∨ W = ⊤

theorem translated {g : V ≃ₗ[ℂ] V} (hg : g ∈ G) {W : Submodule ℂ V} (hw : Stable G W) :
    Stable G (W.map g.toLinearMap) := by
  intro u hu hun x hx
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
  have hi : Unipotent (g⁻¹*u*g) := by
    obtain ⟨k,hk⟩ := hun
    have h := congrArg (LinearEquiv.conjAlgEquiv ℂ g.symm) hk
    rw [map_pow,map_zero,map_sub,map_one,LinearEquiv.conjAlgEquiv_apply] at h
    exact ⟨k,h⟩
  refine Submodule.mem_map.mpr ⟨_,hw _ (G.mul_mem (G.mul_mem (G.inv_mem hg) hu) hg) hi y hy,?_⟩
  change g (g.symm (u (g y))) = _
  rw [g.apply_symm_apply]
  rfl

variable [FiniteDimensional ℂ V]

theorem of_generators (hir : GroupIrreducible G)
    (hgen : G ≤ Subgroup.closure {g ∈ G | Unipotent g}) : Irreducible G := by
  intro W hW
  apply hir W
  intro g hg
  have hgg := hgen hg
  clear hg
  induction hgg using Subgroup.closure_induction with
  | mem u hu => exact hW _ hu.1 hu.2
  | one => exact fun _ hx => hx
  | mul g k _ _ hg hk => exact fun x hx => hg _ (hk x hx)
  | inv g _ hg =>
    have he : W.map g.toLinearMap = W := Submodule.eq_of_le_of_finrank_le
      (Submodule.map_le_iff_le_comap.mpr hg) (g.finrank_map_eq W).ge
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp (he.symm ▸ hx : x ∈ W.map g.toLinearMap)
    change g.symm (g y) ∈ W
    rwa [g.symm_apply_apply]

private theorem kills {T : End ℂ V} (ht : IsNilpotent T) {W : Submodule ℂ V}
    (hw : ∀ x ∈ W, T x ∈ W) : W ≤ LinearMap.ker (T^finrank ℂ W) := by
  let R : End ℂ W := T.restrict hw
  have he (x : W) (k : ℕ) : ((R^k) x).val = (T^k) x.val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',End.mul_apply,pow_succ',End.mul_apply,← ih]
      rfl
  obtain ⟨k,hk⟩ := ht
  intro x hx
  let y : W := ⟨x,hx⟩
  have hm : y ∈ LinearMap.ker (R^k) :=
    LinearMap.mem_ker.mpr (Subtype.ext ((he y k).trans (by rw [hk]; rfl)))
  have hz := LinearMap.mem_ker.mp (End.ker_pow_le_ker_pow_finrank R k hm)
  exact LinearMap.mem_ker.mpr ((he y _).symm.trans (by rw [hz]; rfl))

/-- An action of an irreducible group containing a long unipotent chain
has no proper nonzero subspace stable under the unipotents. -/
theorem of_large_block (hir : GroupIrreducible G) {u : V ≃ₗ[ℂ] V}
    (hu : u ∈ G) (hun : Unipotent u)
    (hlong : (u.toLinearMap - 1 : End ℂ V) ^ (finrank ℂ V / 2) ≠ 0) :
    Irreducible G := by
  classical
  intro S hS
  by_cases hs : S = ⊥
  · exact Or.inl hs
  right
  let P (d : ℕ) := ∃ W : Submodule ℂ V, W ≤ S ∧ W ≠ ⊥ ∧ Stable G W ∧ finrank ℂ W = d
  have hp : ∃ d, P d := ⟨_,S,le_rfl,hs,hS,rfl⟩
  obtain ⟨W,hws,hw0,hw,hd⟩ := Nat.find_spec hp
  let T := {x : V | ∃ g ∈ G, ∃ y ∈ W, g y = x}
  have ht : Submodule.span ℂ T = ⊤ := by
    apply Or.resolve_left (hir _ ?_)
    · intro he
      apply hw0
      apply le_bot_iff.mp
      rw [← he]
      exact fun x hx => Submodule.subset_span ⟨1,G.one_mem,x,hx,rfl⟩
    intro g hg x hx
    induction hx using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
    | mem x hx =>
      obtain ⟨k,hk,y,hy,rfl⟩ := hx
      exact Submodule.subset_span ⟨g*k,G.mul_mem hg hk,y,hy,rfl⟩
  have hbig : finrank ℂ V / 2 < finrank ℂ W := by
    by_contra! hle
    let N : End ℂ V := u.toLinearMap - 1
    have he : Submodule.span ℂ T ≤ LinearMap.ker (N^finrank ℂ W) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,hg,y,hy,rfl⟩
      have hm := kills (T := N) hun (W := W.map g.toLinearMap)
        (fun x hx => Submodule.sub_mem _ (translated G hg hw u hu hun x hx) hx)
      rw [g.finrank_map_eq] at hm
      exact hm (Submodule.mem_map.mpr ⟨y,hy,rfl⟩)
    rw [ht,top_le_iff,LinearMap.ker_eq_top] at he
    exact hlong (pow_eq_zero_of_le hle he)
  have hinv : ∀ g ∈ G, ∀ x ∈ W, g x ∈ W := by
    intro g hg
    let A := W.map g.toLinearMap
    have hi : W ⊓ A ≠ ⊥ := by
      intro hz
      have hr := Submodule.finrank_sup_add_finrank_inf_eq W A
      rw [hz,show finrank ℂ A = _ from g.finrank_map_eq W] at hr
      simp only [finrank_bot,add_zero] at hr
      have hb := (W ⊔ A).finrank_le
      omega
    have hst : Stable G (W ⊓ A) := fun k hk hkn x hx =>
      ⟨hw k hk hkn x hx.1,translated G hg hw k hk hkn x hx.2⟩
    have hmin : finrank ℂ W ≤ finrank ℂ ↥(W ⊓ A) := by
      rw [hd]
      exact Nat.find_min' hp ⟨_,inf_le_left.trans hws,hi,hst,rfl⟩
    have he : W ⊓ A = A := Submodule.eq_of_le_of_finrank_le inf_le_right
      ((g.finrank_map_eq W).le.trans hmin)
    have ha : A ≤ W := he ▸ inf_le_left
    exact Submodule.map_le_iff_le_comap.mp ha
  exact top_unique (((hir W hinv).resolve_left hw0).ge.trans hws)

end
end BinomialPowerSums.UnipotentOrbit
