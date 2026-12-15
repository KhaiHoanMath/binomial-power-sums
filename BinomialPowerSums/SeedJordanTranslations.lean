import BinomialPowerSums.SeedJordanHalfTurn
import BinomialPowerSums.FormalLogTranslations

/-!
# Arbitrary logarithmic translations at zero

The translation parameter may be any complex constant, including the
usual choices for the two local circuits. The coefficient involution
commutes with all these translations and fixes the logarithm.
-/

namespace BinomialPowerSums.SeedJordan

open Polynomial FifthComplex QuarticJet.Frobenius PrimeJet CompanionJets
  SeedFactorialContinuation
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local instance seedJordanTranslationsCharZeroL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance seedJordanTranslationsDifferentialL : Differential L := ⟨laurentD⟩
local notation "Dₓ" => QuarticJet.Frobenius.logDerivative
local notation "toField" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

def translation (c : ℂ) : E ≃ₐ[L] E :=
  FormalLog.translation L (algebraMap ℂ L c)

theorem translation_coefficient (c : ℂ) (a : L) :
    translation c (coefficient a) = coefficient a := (translation c).commutes a

theorem translation_log (c : ℂ) :
    translation c logarithm = logarithm + coefficient (algebraMap ℂ L c) :=
  FormalLog.translation_log L (algebraMap ℂ L c)

theorem translation_add (c d : ℂ) (a : E) :
    translation (c+d) a = translation c (translation d a) := by
  rw [translation,map_add, FormalLog.translation_add]
  rfl

theorem translation_zero (a : E) : translation 0 a = a := by
  rw [translation,map_zero,FormalLog.translation_zero]

theorem translation_derivative (c : ℂ) (a : E) :
    Dₓ (translation c a) = translation c (Dₓ a) := by
  have h : laurentD (algebraMap ℂ L c) = 0 := by
    have he : algebraMap ℂ L c = emb (PowerSeries.C c) := by
      rw [LaurentSeries.algebraMap_apply]
      exact (PowerSeries.coe_C c).symm
    rw [he,PrimeJet.deriv_emb,PowerSeries.derivative_C,map_zero]
  exact FormalLog.derivative_translation L QuarticJet.x⁻¹ (algebraMap ℂ L c) h a

theorem deckLift_squared (a : E) : deckLift (deckLift a) = a := by
  have h (p : L[X]) : deckLift (deckLift (toField p)) = toField p := by
    rw [deckLift_poly, deckLift_poly]
    apply congrArg toField
    ext i : 1
    rw [coeff_map, coeff_map]
    change deck (deck (p.coeff i)) = p.coeff i
    exact deck.symm_apply_apply _
  induction a using RatFunc.induction_on with
  | f p q _ => rw [map_div₀,map_div₀,h,h]

theorem deckLift_translation (c : ℂ) (a : E) :
    deckLift (translation c a) = translation c (deckLift a) := by
  have h (p : L[X]) : deckLift (translation c (toField p)) = translation c (deckLift (toField p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,hp,hq]
    | monomial n b =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      change deckLift (translation c (coefficient b * logarithm ^ n)) =
        translation c (deckLift (coefficient b * logarithm ^ n))
      simp only [map_mul, map_pow, translation_coefficient, deckLift_coefficient,
        deckLift_log, translation_log, map_add, deck_constant]
  induction a using RatFunc.induction_on with
  | f p q _ => simp only [map_div₀,h]

private theorem translation_pureLog (c : ℂ) (u : ℕ → ℂ) (i : ℕ) :
    realize (turn 1 c (pureLog u (X ^ i))) =
      translation c (realize (pureLog u (X ^ i))) := by
  have h : turn 1 c (pureLog u (X ^ i)) = pureLog u ((X+C c)^i) := by
    funext n
    rw [turn_apply, one_pow, one_smul, pureLog, pureLog, smul_comp, pow_comp, X_comp]
  rw [h, realize_eq, realize_eq, poly_pureLog, poly_pureLog, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  change coefficient (emb (PowerSeries.mk u)) *
      (logarithm + coefficient (algebraMap ℂ L c))^i =
    translation c (coefficient (emb (PowerSeries.mk u))) * translation c logarithm ^ i
  rw [translation_coefficient, translation_log]

theorem realize_translation (c : ℂ) {f : LogSeries ℂ} (hf : Bounded f) :
    realize (turn 1 c f) = translation c (realize f) := by
  obtain ⟨k, he⟩ := sum_pureLog hf
  rw [he, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => translation_pureLog _ _ i)

theorem realize_signed_translation (c : ℂ) {f : LogSeries ℂ} (hf : Bounded f) :
    realize (turn (-1) c f) = translation c (deckLift (realize f)) := by
  have he : turn (-1) c f = turn 1 c (scaleX (-1) f) := by
    rw [turn, turn, LinearMap.comp_apply, LinearMap.comp_apply, scaleX_one]
  rw [he, realize_translation _ (hf.scaleX _), realize_deck hf]

end
end BinomialPowerSums.SeedJordan
