import BinomialPowerSums.JetProductLocal

/-!
# Transport of the local data to a common differential extension

Only injectivity and compatibility with the derivation are needed.
-/

namespace BinomialPowerSums.JetProduct

open Set SeedGalois CompanionJets
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 10000

variable {E : Type} [Field E] [Algebra K E] [Differential E]

variable {F : Type} [Field F] [Algebra K F] [Differential F]
  {A : IntermediateField K E} {φ : L →ₐ[K] E} {f : Label}
  (ψ : E →ₐ[K] F) (hψ : ∀ x, (ψ x)′ = ψ x′)

include hψ

theorem Compatible.map (g : A ≃ₐ[K] A) (hg : Compatible A g) :
    let e := A.equivMap ψ
    Compatible (A.map ψ) ((e.symm.trans g).trans e) := by
  intro e s t
  obtain ⟨x,rfl⟩ := e.surjective s
  obtain ⟨y,rfl⟩ := e.surjective t
  change (ψ (x : E))′ = ψ (y : E) → (ψ (g (e.symm (e x)) : E))′ = ψ (g (e.symm (e y)) : E)
  rw [hψ,hψ,e.symm_apply_apply,e.symm_apply_apply]
  exact fun he => congrArg ψ (hg x y (ψ.injective he))

theorem LocalData.map (p : LocalData f φ A) :
    LocalData f (ψ.comp φ) (A.map ψ) := by
  let e := A.equivMap ψ
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x′,p.stable x hx,(hψ x).symm⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := e.surjective z
    obtain ⟨a,ha⟩ := p.fixed x (fun g hg => by
      have h := hz _ (hg.map ψ hψ g)
      change e (g (e.symm (e x))) = e x at h
      rw [e.symm_apply_apply] at h
      exact e.injective h)
    exact ⟨a,by rw [← ha,e.commutes]⟩
  · exact fun j => ⟨_,p.low_mem j,rfl⟩
  obtain ⟨y,a,g,hi,hm,hd,hg,hn⟩ := p.primitives
  refine ⟨ψ ∘ y,e ∘ a,(e.symm.trans g).trans e,
    (independent_map_iff ψ A y).mp hi,?_,?_,hg.map ψ hψ g,?_⟩
  · let U := Algebra.adjoin (A.map ψ) (Set.range (ψ.comp φ ∘ high f))
    intro j
    change ψ (y j) ∈ U
    have h := hm j
    generalize y j = w at h ⊢
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact Algebra.subset_adjoin (Set.mem_range_self (f:=ψ.comp φ ∘ high f) i)
    | algebraMap a => exact U.algebraMap_mem (e a)
    | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact U.mul_mem hx hy
  · intro j
    change (ψ (y j))′ = ψ (a j : E)
    rw [hψ,hd]
  · intro j
    change e (g (e.symm (e (a j)))) = -e (a j)
    rw [e.symm_apply_apply,hn,map_neg]

end
end BinomialPowerSums.JetProduct
