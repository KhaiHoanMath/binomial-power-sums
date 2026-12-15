import BinomialPowerSums.SeedJordanSigned

/-!
# A formal differential automorphism over the alternating parameter

The field automorphism combines the deck transformation on coefficients
with translation by one in the logarithm. The first operation reverses
the `x`-derivative but also reverses the factor `-2x`. Thus their composite
is differential over the original field ℂ(z).
-/

namespace BinomialPowerSums.SeedJordan

open Polynomial FifthComplex QuarticJet.Frobenius PrimeJet CompanionJets SeedFactorialContinuation
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] signedAlgebra signedDifferential
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

local instance seedJordanHalfTurnCharZeroL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance seedJordanHalfTurnDifferentialL : Differential L := ⟨laurentD⟩
local notation "x₀" => QuarticJet.x
local notation "toField" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)
local notation "Dₓ" => QuarticJet.Frobenius.logDerivative

/-- Extend the deck involution to the logarithm field by fixing the
logarithmic variable. -/
def deckLift : E ≃+* E := IsFractionRing.ringEquivOfRingEquiv (A := L[X]) (B := L[X]) (Polynomial.mapEquiv deck)

theorem deckLift_poly (p : L[X]) : deckLift (toField p) = toField (p.map deck.toRingHom) := by
  rw [deckLift, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

theorem deckLift_coefficient (a : L) : deckLift (coefficient a) = coefficient (deck a) := by
  change deckLift (RatFunc.C a) = RatFunc.C (deck a)
  rw [← RatFunc.algebraMap_C, deckLift_poly, map_C, RatFunc.algebraMap_C]
  rfl

theorem deckLift_log : deckLift logarithm = logarithm := by
  rw [logarithm, ← RatFunc.algebraMap_X, deckLift_poly, Polynomial.map_X]

private theorem deckLift_dC (a : L) :
    Dₓ (deckLift (coefficient a)) = -deckLift (Dₓ (coefficient a)) := by
  rw [deckLift_coefficient, QuarticJet.Frobenius.logDerivative,
    FormalLog.derivative_coefficient, FormalLog.derivative_coefficient,
    deckLift_coefficient, deck_derivative, map_neg]

private theorem deckLift_dlog : Dₓ (deckLift logarithm) = -deckLift (Dₓ logarithm) := by
  rw [deckLift_log, logarithm, QuarticJet.Frobenius.logDerivative, FormalLog.derivative_log,
    deckLift_coefficient, map_inv₀ deck, deck_x]
  change coefficient x₀⁻¹ = -coefficient (-x₀)⁻¹
  rw [map_inv₀, map_inv₀, map_neg, inv_neg, neg_neg]

private theorem deckLift_poly_derivative (p : L[X]) :
    Dₓ (deckLift (toField p)) = -deckLift (Dₓ (toField p)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [RatFunc.algebraMap_C]
    exact deckLift_dC a
  | add a b ha hb =>
    simp only [map_add, ha, hb, neg_add]
  | monomial n a ih =>
    have hm (x y : E) (hx : Dₓ (deckLift x) = -deckLift (Dₓ x))
        (hy : Dₓ (deckLift y) = -deckLift (Dₓ y)) :
        Dₓ (deckLift (x*y)) = -deckLift (Dₓ (x*y)) := by
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, hx, hy, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [pow_succ, ← mul_assoc, map_mul _ (C a * X ^ n), RatFunc.algebraMap_X]
    exact hm _ _ ih deckLift_dlog

theorem deckLift_derivative (a : E) : Dₓ (deckLift a) = -deckLift (Dₓ a) := by
  induction a using RatFunc.induction_on with
  | f p q _ =>
    simp only [map_div₀, Derivation.leibniz_div, smul_eq_mul, deckLift_poly_derivative,
      map_sub, map_mul, map_pow, map_inv₀]
    ring

/-- Formal monodromy, including the nontrivial deck transformation. -/
def halfTurn : E ≃ₐ[K] E :=
  { deckLift.trans (FormalLog.turn L).toRingEquiv with
    commutes' := by
      intro a
      change FormalLog.turn L (deckLift (coefficient (signedPull (algebraMap K L a)))) =
        coefficient (signedPull (algebraMap K L a))
      rw [deckLift_coefficient, deck_signedPull, FormalLog.turn_coefficient] }

theorem halfTurn_apply (a : E) : halfTurn a = FifthComplex.turn (deckLift a) := rfl

theorem halfTurn_coefficient (a : L) : halfTurn (coefficient a) = coefficient (deck a) := by
  rw [halfTurn_apply, deckLift_coefficient, FifthComplex.turn_apply, monodromy_coefficient]

theorem halfTurn_log : halfTurn logarithm = logarithm + 1 := by
  rw [halfTurn_apply, deckLift_log, FifthComplex.turn_apply, monodromy_logarithm]

theorem halfTurn_derivative (a : E) :
    signedDerivative (halfTurn a) = halfTurn (signedDerivative a) := by
  rw [signedDerivative, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul,
    map_mul, map_inv₀, map_neg, map_mul, map_ofNat, halfTurn_coefficient, deck_x, map_neg,
    halfTurn_apply, FifthComplex.turn_derivative, deckLift_derivative, map_neg, halfTurn_apply]
  rw [mul_neg 2, neg_neg, inv_neg, neg_mul, mul_neg, neg_neg]

variable {f : LogSeries ℂ}

theorem Bounded.scaleX (hf : Bounded f) (a : ℂ) : Bounded (scaleX a f) := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k, fun n i hi => ?_⟩
  change (a ^ n • f n).coeff i = 0
  rw [coeff_smul, hk n i hi, smul_zero]

theorem realize_deck (hf : Bounded f) : realize (scaleX (-1) f) = deckLift (realize f) := by
  rw [realize_eq, realize_eq, deckLift_poly]
  apply congrArg toField
  ext i n
  rw [coeff_map, poly_coeff hf, poly_coeff (hf.scaleX _)]
  change (slice i (scaleX (-1) f) : L).coeff n = (deck (slice i f : L)).coeff n
  rw [deck_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe, coeff_slice, coeff_slice]
  change (if n < 0 then 0 else ((-1 : ℂ) ^ n.natAbs • f n.natAbs).coeff i) = _
  by_cases hn : n < 0
  · rw [if_pos hn, if_pos hn, mul_zero]
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
  simp [hn]

theorem realize_halfTurn (hf : Bounded f) :
    realize (turn (-1) 1 f) = halfTurn (realize f) := by
  have he : turn (-1) 1 f = turn 1 1 (scaleX (-1) f) := by
    rw [turn, turn, LinearMap.comp_apply, LinearMap.comp_apply, scaleX_one]
  rw [he, realize_turn (hf.scaleX _), realize_deck hf, halfTurn_apply]

end
end BinomialPowerSums.SeedJordan
