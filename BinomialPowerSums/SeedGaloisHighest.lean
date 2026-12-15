import BinomialPowerSums.SeedGaloisSubgroup

/-!
# A long unipotent direction on any prescribed nonzero vector

In an irreducible representation the orbit of a nonzero vector spans.
One translate therefore has a nonzero component at the top of the
longest chain. Conjugation puts this direction on the original vector.
-/

namespace BinomialPowerSums.UnipotentOrbit

open Polynomial Module
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
set_option maxHeartbeats 500000

variable (G : Subgroup (V ≃ₗ[ℂ] V))

def Height (G : Subgroup (V ≃ₗ[ℂ] V)) (d : ℕ) : Prop :=
  ∀ x : V, x ≠ 0 → ∃ u ∈ G, (u.toLinearMap - 1 : End ℂ V)^(d+1) = 0 ∧
    ((u.toLinearMap - 1 : End ℂ V)^d) x ≠ 0

theorem height_of_chain (hir : GroupIrreducible G) {u : V ≃ₗ[ℂ] V} (hu : u ∈ G)
    {d : ℕ} (hz : (u.toLinearMap - 1 : End ℂ V)^(d+1) = 0)
    (hne : (u.toLinearMap - 1 : End ℂ V)^d ≠ 0) : Height G d := by
  intro x hx
  let N : End ℂ V := u.toLinearMap - 1
  let W := ⨅ g : G, (LinearMap.ker (N^d)).comap g.val.toLinearMap
  have mem (y) : y ∈ W ↔ ∀ g : G, (N^d) (g.val y) = 0 :=
    by simp only [W,Submodule.mem_iInf,Submodule.mem_comap,LinearMap.mem_ker,LinearEquiv.coe_coe]
  have stable : ∀ g ∈ G, ∀ y ∈ W, g y ∈ W := by
    intro g hg y hy
    exact (mem _).mpr fun k => (mem y).mp hy (k*(⟨g,hg⟩ : G))
  have htop : W ≠ ⊤ := by
    intro he
    apply hne
    exact LinearMap.ext fun y => (mem y).mp (by rw [he]; trivial) 1
  have hxm : x ∉ W := by rwa [(hir W stable).resolve_right htop,Submodule.mem_bot]
  rw [mem] at hxm
  obtain ⟨g,hg⟩ := not_forall.mp hxm
  let v := g.val⁻¹*u*g.val
  have he (k : ℕ) : (v.toLinearMap - 1 : End ℂ V)^k =
      LinearEquiv.conjAlgEquiv ℂ g.val.symm (N^k) := by
    rw [map_pow,show N = u.toLinearMap - 1 from rfl,map_sub,map_one,
      LinearEquiv.conjAlgEquiv_apply]
    rfl
  refine ⟨v,G.mul_mem (G.mul_mem (G.inv_mem g.prop) hu) g.prop,?_,?_⟩
  · rw [he,show N^(d+1) = 0 from hz,map_zero]
  · rw [he,LinearEquiv.conjAlgEquiv_apply]
    exact (map_ne_zero_iff g.val.symm g.val.symm.injective).mpr hg

end
end BinomialPowerSums.UnipotentOrbit
