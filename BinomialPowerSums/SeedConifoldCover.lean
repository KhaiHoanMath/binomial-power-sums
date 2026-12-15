import BinomialPowerSums.SeedConifoldDescent
import BinomialPowerSums.SeedConifoldDeck

/-!
# Descent of an invariant pairing from the quadratic cover

The covering subgroup consists of those automorphisms preserving x
when x is in the solution field, and is the whole group otherwise.
It is sufficient to check invariance on this subgroup.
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

local instance coverCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance coverDiffL : Differential L := ⟨CompanionJets.laurentD⟩
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

open QuarticJet.Frobenius

variable (r : ℕ) (hr : 2 ≤ r)

local notation "χ" => coefficient QuarticJet.x

def coverGroup : Subgroup (automorphisms (alternatingFrame r hr).Extension) where
  carrier := {σ | ∀ x : (alternatingFrame r hr).Extension, x.val = χ → σ.val x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ x hx
    change σ.val (τ.val x) = x
    rw [hτ x hx,hσ x hx]
  inv_mem' := by
    intro σ hσ x hx
    change σ.val.symm x = x
    exact σ.val.symm_apply_eq.mpr (hσ x hx).symm

theorem coverGroup_relation {σ : automorphisms (alternatingFrame r hr).Extension}
    (hσ : σ ∈ coverGroup r hr) (x y : (alternatingFrame r hr).Extension)
    (h : χ * x.val + y.val = 0) :
    χ * (σ.val x).val + (σ.val y).val = 0 := by
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := by
      apply Subtype.ext
      simpa only [ZeroMemClass.coe_zero,mul_zero,zero_add] using h
    rw [hy,map_zero,ZeroMemClass.coe_zero,mul_zero,add_zero]
  have hx' : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  have he : (-y / x).val = χ := by
    change -y.val / x.val = _
    exact (div_eq_iff hx').mpr (eq_neg_of_add_eq_zero_left h).symm
  have hp := hσ (-y / x) he
  rw [map_div₀,map_neg] at hp
  have hm := (div_eq_iff ((map_ne_zero_iff σ.val σ.val.injective).mpr hx)).mp hp
  have hv := congrArg Subtype.val hm
  change -(σ.val y).val = (-y/x).val * (σ.val x).val at hv
  rw [he] at hv
  rw [← hv,neg_add_cancel]

theorem coverGroup_descent {F : LinearMap.BilinForm ℂ (Fin (r^2/4) → ℂ)}
    (h : ∀ σ ∈ coverGroup r hr, ∀ x y,
      F (((alternatingFrame r hr).closed.actionMatrix σ).mulVec x)
        (((alternatingFrame r hr).closed.actionMatrix σ).mulVec y) = F x y) :
    GaloisProperties.Preserves (alternatingFrame r hr) F := by
  let B := alternatingFrame r hr
  by_cases hx : χ ∈ B.field
  · let a : B.Extension := ⟨χ,hx⟩
    let τ := alternatingOrigin r hr (Multiplicative.ofAdd 1) * alternatingDeck r hr
    have ha : τ.val a = -a := by
      apply Subtype.ext
      change translation 1 (deckLift χ) = -χ
      rw [deckLift_coefficient,deck_x,map_neg,map_neg,translation_coefficient]
    have hh : a^2 = algebraMap K B.Extension (-RatFunc.X) := by
      apply Subtype.ext
      change χ^2 = signedMap (-RatFunc.X)
      rw [map_neg,signedMap_X,neg_neg]
    refine (alternating_galois r hr).descend_pairing hr
      (alternatingOrigin_blocks r hr one_ne_zero) ha ?_ ?_
    · intro σ
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [← map_pow,hh,σ.val.commutes]
    · intro σ hs
      apply h
      intro x he
      have hv : x = a := Subtype.ext he
      rwa [hv]
  · intro σ
    apply h
    intro x he
    exact (hx (he ▸ x.prop)).elim

end
end BinomialPowerSums.SeedGalois
