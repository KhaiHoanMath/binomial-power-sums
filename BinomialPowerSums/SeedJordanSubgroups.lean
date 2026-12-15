import BinomialPowerSums.SeedGaloisOrigin
import BinomialPowerSums.SeedJordanTranslations
import BinomialPowerSums.SeedJordanPowers

/-!
# The local substitutions as automorphisms of the generated fields

We restrict the full additive group of logarithmic translations, and
on the alternating side the commuting deck involution, to the respective
solution fields. For every nonzero translation parameter the ordinary
turn and the signed half-turn give the prescribed Jordan basis.
-/

namespace BinomialPowerSums.SeedGalois

open ComplexSeed SeedJordan SeedFactorialContinuation SeedScalarProductRankContinuation
  FifthComplex QuarticJet.Frobenius
open scoped Differential LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 5000

section

variable {F V : Type} [Field F] [Algebra K F] [Algebra ℂ F] [IsScalarTower ℂ K F]
  [Differential F] [DifferentialAlgebra K F] {r n : ℕ} {u : ℕ → ℂ}
  [AddCommGroup V] [Module ℂ V] {W : Submodule ℂ V}

/-- Track the specified ambient automorphism, including its value on
the field generators, through the change of horizontal basis. -/
theorem makeFrame_blocks (hm : Least u n)
    (hn : 0 < n) (b : Module.Basis (Fin n) ℂ W) (y : W →ₗ[ℂ] F)
    (hi : Function.Injective y)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ,a = algebraMap ℂ F c)
    (he : ∀ w : W, ∀ R : Fin (n+1) → K, (∑ i,R i • jet u i.val) = 0 →
      (∑ i,algebraMap K F (R i) * Differential.deriv^[i.val] (y w)) = 0)
    (σ : automorphisms F) {T : Module.End ℂ V}
    (heq : ∀ f g : W, g.val = T f.val → σ.val (y f) = y g)
    {h : Fin r → ℕ} {χ : Fin r → ℂ} (hT : HasBlocks W T h χ) :
    MatrixBlocks ((makeFrame hm hn b y hi hc he).closed.actionMatrix
      ((makeFrame hm hn b y hi hc he).restriction σ)) h χ := by
  let B := makeFrame hm hn b y hi hc he
  rw [Frame.actionMatrix_restriction]
  refine B.action_blocks σ b (vectorMap y hc) (fun i v => rfl) ?_ hT
  intro f g v hfg
  change σ.val (functional (y f) v) = functional (y g) v
  rw [functional_equivariant,heq f g hfg]

end

local instance seedJordanSubgroupsCharZeroL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance seedJordanSubgroupsDifferentialL : Differential L := ⟨CompanionJets.laurentD⟩

variable (r : ℕ) (hr : 2 ≤ r)

section Ordinary

attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance seedJordanSubgroupsDifferentialE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

def ordinaryTranslation (c : ℂ) : automorphisms E :=
  ⟨{ (translation c).toRingEquiv with
       commutes' := fun a => translation_coefficient c (algebraMap K L a) },
    translation_derivative c⟩

def ordinaryTranslationHom : Multiplicative ℂ →* automorphisms E where
  toFun c := ordinaryTranslation c.toAdd
  map_one' := by
    apply Subtype.ext
    apply AlgEquiv.ext
    exact translation_zero
  map_mul' c d := by
    apply Subtype.ext
    apply AlgEquiv.ext
    exact translation_add c.toAdd d.toAdd

/-- The additive subgroup at the origin in the ordinary solution field. -/
def ordinaryOrigin : Multiplicative ℂ →* automorphisms (ordinaryFrame r hr).Extension :=
  (ordinaryFrame r hr).restriction.comp ordinaryTranslationHom

theorem ordinaryOrigin_blocks {c : ℂ} (hc : c ≠ 0) :
    MatrixBlocks ((ordinaryFrame r hr).closed.actionMatrix
      (ordinaryOrigin r hr (Multiplicative.ofAdd c))) (@ordinaryHeight r) (fun _ => 1) := by
  refine makeFrame_blocks (ordinary_least r hr) _ _ (realize.comp (restoredProductSpace r).subtype)
    _ _ _ (ordinaryTranslation c) ?_ (ordinary_restored hr hc)
  intro f g hg
  change translation c (realize f.val) = realize g.val
  rw [hg,realize_translation _ (bounded_ordinary hr f.prop)]

end Ordinary

section Alternating

attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

def signedTranslation (c : ℂ) : automorphisms E := by
  refine ⟨{ (translation c).toRingEquiv with
    commutes' := fun a => translation_coefficient c (signedPull (algebraMap K L a)) }, ?_⟩
  intro x
  change signedDerivative (translation c x) = translation c (signedDerivative x)
  rw [signedDerivative, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul,
    smul_eq_mul, translation_derivative, map_mul, map_inv₀, map_neg, map_mul,
    map_ofNat, translation_coefficient]

def signedTranslationHom : Multiplicative ℂ →* automorphisms E where
  toFun c := signedTranslation c.toAdd
  map_one' := by
    apply Subtype.ext
    apply AlgEquiv.ext
    exact translation_zero
  map_mul' c d := by
    apply Subtype.ext
    apply AlgEquiv.ext
    exact translation_add c.toAdd d.toAdd

def signedDeck : automorphisms E := by
  refine ⟨{ deckLift with commutes' := fun a => ?_ }, ?_⟩
  · change deckLift (coefficient (signedPull (algebraMap K L a))) =
      coefficient (signedPull (algebraMap K L a))
    rw [deckLift_coefficient,deck_signedPull]
  · intro x
    change signedDerivative (deckLift x) = deckLift (signedDerivative x)
    rw [signedDerivative, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul,
      smul_eq_mul, deckLift_derivative, map_mul, map_inv₀, map_neg, map_mul, map_ofNat,
      deckLift_coefficient, deck_x, map_neg, mul_neg 2, neg_neg, inv_neg, neg_mul,
      mul_neg, neg_neg]

theorem signedDeck_square : signedDeck ^ 2 = 1 := by
  rw [pow_two]
  apply Subtype.ext
  apply AlgEquiv.ext
  exact deckLift_squared

theorem signedDeck_commute (c : Multiplicative ℂ) :
    Commute signedDeck (signedTranslationHom c) := by
  change signedDeck * signedTranslationHom c = signedTranslationHom c * signedDeck
  apply Subtype.ext
  apply AlgEquiv.ext
  exact deckLift_translation c.toAdd

/-- Pure translations in the alternating solution field, without a
deck transformation. -/
def alternatingOrigin : Multiplicative ℂ →* automorphisms (alternatingFrame r hr).Extension :=
  (alternatingFrame r hr).restriction.comp signedTranslationHom

def alternatingDeck : automorphisms (alternatingFrame r hr).Extension :=
  (alternatingFrame r hr).restriction signedDeck

theorem alternatingDeck_square : alternatingDeck r hr ^ 2 = 1 := by
  rw [alternatingDeck,← map_pow,signedDeck_square,map_one]

theorem alternatingDeck_commute (c : Multiplicative ℂ) :
    Commute (alternatingDeck r hr) (alternatingOrigin r hr c) :=
  (signedDeck_commute c).map _

theorem alternatingOrigin_blocks {c : ℂ} (hc : c ≠ 0) :
    MatrixBlocks ((alternatingFrame r hr).closed.actionMatrix
      (alternatingOrigin r hr (Multiplicative.ofAdd c) * alternatingDeck r hr))
      (@alternatingHeight r) (fun j => (-1 : ℂ)^j.val) := by
  change MatrixBlocks ((alternatingFrame r hr).closed.actionMatrix
    ((alternatingFrame r hr).restriction (signedTranslation c) *
      (alternatingFrame r hr).restriction signedDeck)) _ _
  rw [← map_mul]
  refine makeFrame_blocks (alternating_least r hr) _ _
    (realize.comp (restoredAlternatingProductSpace r).subtype)
    _ _ _ (signedTranslation c * signedDeck) ?_ (alternating_restored hr hc)
  intro f g hg
  change translation c (deckLift (realize f.val)) = realize g.val
  rw [hg,realize_signed_translation _ (bounded_alternating hr f.prop)]

end Alternating

end
end BinomialPowerSums.SeedGalois
