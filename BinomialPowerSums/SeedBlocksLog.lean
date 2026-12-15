import BinomialPowerSums.SeedBlocksTaylorProducts
import BinomialPowerSums.SeedBlocksTurn

/-!
# Algebraic elements in the formal logarithm field

An algebraic element of a rational function field over the constants
belongs to the constant field. For the signed seed, the ambient Laurent
field is itself a quadratic pullback and we descend deck invariants by
reading off the even coefficients.
-/

namespace BinomialPowerSums.SeedGalois

open FifthComplex (K L)
open SeedJordan Polynomial
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 5500

private theorem rat_constant {F : Type} [Field F] {x : RatFunc F}
    (hx : IsAlgebraic F x) : ∃ y : F, algebraMap F (RatFunc F) y = x := by
  by_cases hn : x = 0
  · exact ⟨0,(map_zero _).trans hn.symm⟩
  have h : IsIntegral F[X] x := hx.isIntegral.tower_top
  have h' : IsIntegral F[X] x⁻¹ := hx.inv.isIntegral.tower_top
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  obtain ⟨q,hq⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h'
  have hu : IsUnit p := by
    refine isUnit_iff_dvd_one.mpr ⟨q,RatFunc.algebraMap_injective F ?_⟩
    rw [map_one,map_mul,hp,hq,mul_inv_cancel₀ hn]
  obtain ⟨y,_,rfl⟩ := Polynomial.isUnit_iff.mp hu
  refine ⟨y,?_⟩
  rwa [RatFunc.algebraMap_C,← RatFunc.algebraMap_eq_C] at hp

theorem algebraic_laurent {A : Type} [Field A] [Algebra K A]
    (f : A →+* RatFunc L) (g : K →+* L)
    (he : ∀ a, f (algebraMap K A a) = algebraMap L (RatFunc L) (g a))
    {x : A} (hx : IsAlgebraic K x) : ∃ y : L, algebraMap L (RatFunc L) y = f x := by
  apply rat_constant
  obtain ⟨P,hP,hx⟩ := hx
  refine ⟨P.map g,(Polynomial.map_ne_zero hP),?_⟩
  have h₁ : (algebraMap L (RatFunc L)).comp g = f.comp (algebraMap K A) :=
    RingHom.ext fun a => (he a).symm
  have ht := congrArg f hx
  rw [aeval_def,hom_eval₂,map_zero] at ht
  rw [aeval_def,Polynomial.eval₂_map,h₁]
  exact ht

private def half (y : L) : L where
  coeff n := (-1 : ℂ)^n * y.coeff (2*n)
  isPWO_support' := by
    apply Set.IsWF.isPWO
    apply BddBelow.wellFoundedOn_lt
    refine ⟨y.order / 2,?_⟩
    intro n hn
    have hl : y.order ≤ 2*n := by
      by_contra! he
      exact hn (by dsimp only; rw [HahnSeries.coeff_eq_zero_of_lt_order he,mul_zero])
    omega

theorem signedPull_of_deck {y : L} (hy : deck y = y) :
    ∃ x : L, signedPull x = y := by
  refine ⟨half y,?_⟩
  ext n
  by_cases hn : 2 ∣ n
  · obtain ⟨m,rfl⟩ := hn
    rw [signedPull_coeff]
    change (-1 : ℂ)^m * ((-1 : ℂ)^m * y.coeff (2*m)) = _
    rw [← mul_assoc,← mul_zpow]
    simp
  rw [signedPull_coeff_off _ _ hn]
  have hb := congrArg (fun a : L => a.coeff n) hy
  change (deck y).coeff n = _ at hb
  rw [deck_coeff,show (-1 : ℂ)^n = -1 by
    conv_lhs => arg 2; rw [show n = 2*(n/2)+1 by omega]
    rw [zpow_add₀ (by simp : (-1:ℂ) ≠ 0),zpow_mul]
    norm_num,neg_one_mul] at hb
  exact (neg_eq_self.mp hb).symm

end
end BinomialPowerSums.SeedGalois
