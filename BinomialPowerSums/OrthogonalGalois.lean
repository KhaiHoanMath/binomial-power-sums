import BinomialPowerSums.OrthogonalGeneration
import BinomialPowerSums.OrthogonalField
import BinomialPowerSums.SeedJordanCriterion

/-!
# Full isometry groups of generated solution fields

For a nonzero invariant form of either parity, irreducibility under the
unipotents reduces fullness to a single variation of rank one. In the
orthogonal case the line argument applies directly to the differential
automorphisms of the field, including the component of determinant −1.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

open OrthogonalClosure OrthogonalClosure.Specialization

open GaloisProperties

variable {F : LinearMap.BilinForm ℂ (Fin n → ℂ)}

theorem GaloisProperties.orthogonal (hb : GaloisProperties B h χ)
    (hir : UnipotentOrbit.Irreducible B.image)
    (hf : Preserves B F) (hn : F ≠ 0) (hs : F.IsSymm)
    (hv : RankOneVariation B.image) : FullIsometryGroup B.image F := by
  obtain ⟨σ,_,_,_,v,hv0,he⟩ := hb.reflection hf hn hs hv
  have ha : Axis F B.image v := by
    refine ⟨σ,LinearEquiv.ext fun x => ?_⟩
    exact (he x).trans (mirror_apply F v x).symm
  have hall := all_axes F B.image hs hf.image
    (B.closed.closed_axes B.closed_generates F) hir ha hv0
  exact fun e => ⟨hf.image e,generated F B.image hs (hb.nondegenerate hf hn) hf.image hall e⟩

theorem FullIsometryGroup.symmetric_variation {V : Type} [AddCommGroup V] [Module ℂ V]
    {G : Subgroup (V ≃ₗ[ℂ] V)} {f : LinearMap.BilinForm ℂ V}
    (hg : FullIsometryGroup G f) (hn : f ≠ 0) (hs : f.IsSymm) : RankOneVariation G := by
  obtain ⟨v,hv⟩ : ∃ v, f v v ≠ 0 := by
    by_contra! h
    apply hn
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    change f x y = 0
    have he := h (x+y)
    simp only [map_add,LinearMap.add_apply,h,hs.eq y x] at he
    linear_combination he / 2
  have hv' : v ≠ 0 := fun h => hv (by rw [h,map_zero])
  refine ⟨_,(hg _).2 (isometry f hs v),?_,v,hv',fun x => ⟨-(2 * f v x / f v v),?_⟩⟩
  · intro he
    have hx : mirror f v v = v := DFunLike.congr_fun he v
    rw [mirror_apply,mul_div_assoc,div_self hv,mul_one,sub_eq_self] at hx
    exact smul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hv' hx
  · rw [mirror_apply,neg_smul]
    abel

theorem GaloisProperties.full_iff_variation (hb : GaloisProperties B h χ)
    (hir : UnipotentOrbit.Irreducible B.image) (hf : Preserves B F) (hn : F ≠ 0)
    (hs : ∀ x y, F y x = (-1 : ℂ)^r * F x y) :
    FullIsometryGroup B.image F ↔ RankOneVariation B.image := by
  rcases Nat.even_or_odd r with he|ho
  · have hsym : F.IsSymm := ⟨fun x y => by rw [hs y x,he.neg_one_pow,one_mul]⟩
    exact ⟨fun hg => hg.symmetric_variation hn hsym,hb.orthogonal hir hf hn hsym⟩
  · have ha := alt_of_odd ho hs
    exact ⟨fun hg => hg.variation hn ha,hb.symplectic hir hf hn ha⟩

end
end BinomialPowerSums.SeedGalois
