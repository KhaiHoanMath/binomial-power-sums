import BinomialPowerSums.SignedCriticalNormal
import BinomialPowerSums.JetProductSupport

/-!
# Normal generation on the actual differential fields

Faithfulness identifies the automorphisms with their linear image.
The criterion is expressed intrinsically on the differential subfield,
so it also applies to its copy on the common cover.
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

/-- The compatible conjugates of σ generate all compatible automorphisms. -/
def Generates (A : IntermediateField K E) (σ : A ≃ₐ[K] A) :=
  ∀ N : Subgroup (A ≃ₐ[K] A), σ ∈ N →
    (∀ τ, Compatible A τ → ∀ g ∈ N, τ*g*τ⁻¹ ∈ N) → ∀ τ, Compatible A τ → τ ∈ N

variable {U : Type} [Field U] [Algebra K U] [Differential U]
    {A : IntermediateField K E} (ψ : E →ₐ[K] U) (hψ : ∀ x, (ψ x)′ = ψ x′)

include hψ

theorem Compatible.unmap (g : A.map ψ ≃ₐ[K] A.map ψ) (hg : Compatible (A.map ψ) g) :
    Compatible A ((A.equivMap ψ).autCongr.symm g) := by
  let e := A.equivMap ψ
  intro x y h
  have he := hg (e x) (e y) (by change (ψ (x : E))′ = ψ (y : E); rw [hψ,h])
  apply ψ.injective
  change ψ (e.symm (g (e x)) : E)′ = ψ (e.symm (g (e y)) : E)
  rw [← hψ]
  change (e (e.symm (g (e x))) : U)′ = (e (e.symm (g (e y))) : U)
  rwa [e.apply_symm_apply,e.apply_symm_apply]

theorem Generates.map (g : A ≃ₐ[K] A) (hg : Generates A g) :
    let e := A.equivMap ψ
    Generates (A.map ψ) ((e.symm.trans g).trans e) := by
  intro e N hn hconj τ hτ
  let f := e.autCongr
  have h := hg (N.comap f.toMonoidHom) hn (by
    intro σ hσ ρ hρ
    change f (σ * ρ * σ⁻¹) ∈ N
    rw [map_mul,map_mul,map_inv]
    exact hconj _ (hσ.map ψ hψ σ) _ hρ) (f.symm τ) (hτ.unmap ψ hψ τ)
  change f (f.symm τ) ∈ N at h
  rwa [f.apply_symm_apply] at h

end
end BinomialPowerSums.JetProduct

namespace BinomialPowerSums.SeedGalois

open JetProduct
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 8000

variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

theorem GaloisProperties.normal_eq_top (hb : GaloisProperties B h χ) (hi : ClassicalImage r B)
    (N : Subgroup (automorphisms B.Extension)) (hn : N.Normal)
    (hv : RankOneVariation (N.map B.closed.linearAction)) : N = ⊤ := by
  obtain ⟨F,hF,hfull⟩ := hi
  obtain ⟨_,⟨σ,hσ,rfl⟩,hvar⟩ := hv
  let f : automorphisms B.Extension →* B.image := B.closed.linearAction.rangeRestrict
  have hf : Function.Injective f := by
    intro x y he
    apply hb.faithful
    apply Units.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    exact DFunLike.congr_fun (congrArg Subtype.val he) (Pi.single i 1)
  have hgen : Subgroup.normalClosure ({f σ} : Set B.image) = ⊤ := by
    refine hfull.normal_generation hF.perfect ?_ _ hvar
    rcases Nat.even_or_odd r with he|ho
    · exact Or.inl (hF.symmetric he)
    · exact Or.inr (hF.alternating ho)
  let : (N.map f).Normal := hn.map f B.closed.linearAction.rangeRestrict_surjective
  have hle : (⊤ : Subgroup B.image) ≤ N.map f := by
    rw [← hgen]
    exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr ⟨σ,hσ,rfl⟩)
  apply top_le_iff.mp
  intro a _
  obtain ⟨b,hb',he⟩ := hle (show f a ∈ ⊤ from trivial)
  exact hf he ▸ hb'

theorem GaloisProperties.generates (hb : GaloisProperties B h χ) (hi : ClassicalImage r B)
    (σ : automorphisms B.Extension) (hv : RankOneElement (B.closed.linearAction σ)) :
    Generates B.field σ.val := by
  intro N hσ hc τ hτ
  let A := N.comap (automorphisms B.Extension).subtype
  have hn : A.Normal := by
    constructor
    intro g hg ρ
    exact hc ρ.val (fun x y he =>
      congrArg Subtype.val ((ρ.prop x).trans (congrArg ρ.val (Subtype.ext he)))) _ hg
  have ht := hb.normal_eq_top hi A hn ⟨_,⟨σ,hσ,rfl⟩,hv⟩
  let ρ : automorphisms B.Extension := ⟨τ,fun x => Subtype.ext (hτ x x′ rfl)⟩
  change ρ ∈ A
  rw [ht]
  trivial

end
end BinomialPowerSums.SeedGalois
