import BinomialPowerSums.SeedConifoldCover
import BinomialPowerSums.SeedConifoldCompositum

/-!
# Linear substitutions preserving the ordinary parameter on the cover

Every element of the covering subgroup extends to the compositum of
the signed solution field with the rational function field in x, and
fixes this latter field pointwise. This provides a direct way to apply
an automorphism to pairings with coefficients rational in x.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan FifthComplex
open scoped Differential LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 5000

local instance extCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance extDiffL : Differential L := ⟨CompanionJets.laurentD⟩
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

open QuarticJet.Frobenius Polynomial
open scoped Polynomial

local notation "χ" => coefficient QuarticJet.x

private def ordinaryMap : K →+* E := coefficient.comp (algebraMap K L)

private theorem ordinaryMap_X : ordinaryMap RatFunc.X = χ := by
  change coefficient (algebraMap K L RatFunc.X) = _
  rw [← RatFunc.algebraMap_X]
  change coefficient (((Polynomial.X : ℂ[X]) : K) : L) = _
  rw [← RatFunc.coe_coe,Polynomial.coe_X]
  rfl

private theorem ordinaryMap_constant (a : ℂ) :
    ordinaryMap (algebraMap ℂ K a) = algebraMap ℂ E a := by
  change coefficient (algebraMap K L (algebraMap ℂ K a)) = _
  rw [RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C]
  change coefficient (((Polynomial.C a : K) : L)) = _
  rw [← RatFunc.coe_coe,Polynomial.coe_C,PowerSeries.coe_C,← LaurentSeries.algebraMap_apply]
  exact coefficient_complex a

private theorem ordinary_fixed (S : Subfield E) (φ : S →+* E)
    (hx : ∃ x : S, x.val = χ ∧ φ x = χ)
    (hc : ∀ a : ℂ, ∃ x : S, x.val = algebraMap ℂ E a ∧ φ x = algebraMap ℂ E a)
    (t : K) : ∃ x : S, x.val = ordinaryMap t ∧ φ x = ordinaryMap t := by
  have hp (P : ℂ[X]) :
      ∃ x : S, x.val = ordinaryMap (algebraMap ℂ[X] K P) ∧
        φ x = ordinaryMap (algebraMap ℂ[X] K P) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      obtain ⟨u,hu,hu'⟩ := hP
      obtain ⟨v,hv,hv'⟩ := hQ
      exact ⟨u+v,by rw [map_add,map_add,← hu,← hv]; rfl,
        by rw [map_add,hu',hv',map_add,map_add]⟩
    | monomial n a =>
      obtain ⟨u,hu,hu'⟩ := hc a
      obtain ⟨v,hv,hv'⟩ := hx
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_X,
        RatFunc.algebraMap_C,← RatFunc.algebraMap_eq_C,map_mul,map_pow,
        ordinaryMap_constant,ordinaryMap_X]
      exact ⟨u*v^n,by rw [← hu,← hv]; rfl,by rw [map_mul,map_pow,hu',hv']⟩
  induction t using RatFunc.induction_on with
  | f P Q _ =>
    obtain ⟨u,hu,hu'⟩ := hp P
    obtain ⟨v,hv,hv'⟩ := hp Q
    rw [map_div₀]
    exact ⟨u/v,by rw [← hu,← hv]; rfl,by rw [map_div₀,hu',hv']⟩

theorem coverGroup_extension (r : ℕ) (hr : 2 ≤ r)
    {σ : automorphisms (alternatingFrame r hr).Extension} (hσ : σ ∈ coverGroup r hr) :
    ∃ F : Subfield E, (∀ x : (alternatingFrame r hr).Extension, x.val ∈ F) ∧
      (∀ a : K, coefficient (algebraMap K L a) ∈ F) ∧ ∃ φ : F →+* E,
      (∀ (x : (alternatingFrame r hr).Extension) (hx : x.val ∈ F),
        φ ⟨x.val,hx⟩ = (σ.val x).val) ∧
      ∀ (a : K) (ha : coefficient (algebraMap K L a) ∈ F),
        φ ⟨coefficient (algebraMap K L a),ha⟩ = coefficient (algebraMap K L a) := by
  let B := alternatingFrame r hr
  let f := B.field.val.toRingHom
  let g := f.comp σ.val.toRingHom
  let z := algebraMap K B.Extension (-RatFunc.X)
  have hf : f z = χ^2 := by
    change signedMap (-RatFunc.X) = _
    rw [map_neg,signedMap_X,neg_neg]
  have hg : g z = χ^2 := by
    change f (σ.val (algebraMap K B.Extension (-RatFunc.X))) = _
    rw [σ.val.commutes]
    exact hf
  obtain ⟨S,hs,hx,φ,hφ,hχ⟩ := QuadraticExtension.extension f g χ hf hg
    (coverGroup_relation r hr hσ)
  have hc (c : ℂ) : ∃ x : S, x.val = algebraMap ℂ E c ∧ φ x = algebraMap ℂ E c := by
    let y := algebraMap ℂ B.Extension c
    have hy : f y = algebraMap ℂ E c := by
      change (algebraMap ℂ B.Extension c : E) = _
      exact (IsScalarTower.algebraMap_apply ℂ K E c).symm
    refine ⟨⟨_,hs y⟩,hy,(hφ y _).trans ?_⟩
    change f (σ.val (algebraMap ℂ B.Extension c)) = _
    rw [Frame.automorphism_constant]
    exact hy
  have he := ordinary_fixed S φ ⟨⟨_,hx⟩,rfl,hχ hx⟩ hc
  refine ⟨S,hs,?_,φ,hφ,?_⟩
  · intro a
    obtain ⟨x,h,_⟩ := he a
    change ordinaryMap a ∈ S
    rw [← h]
    exact x.prop
  · intro a ha
    obtain ⟨x,hx',hy⟩ := he a
    exact (congrArg φ (Subtype.ext hx'.symm)).trans hy

end
end BinomialPowerSums.SeedGalois
