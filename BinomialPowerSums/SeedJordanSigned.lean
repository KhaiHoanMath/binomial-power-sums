import BinomialPowerSums.SeedJordanDeck

/-!
# The original alternating parameter inside the logarithm field

We equip the logarithm field with its ℂ(z)-algebra structure for
`z = -x²`. Under this inclusion the ordinary parameter derivative
extends as `-(2x)⁻¹ ∂x`. The same substitution is defined on the
whole Laurent field of the original parameter.
-/

namespace BinomialPowerSums.SeedJordan

open FifthComplex QuarticJet.Frobenius PrimeJet CompanionJets SeedScalarTaylorContinuation
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local instance seedJordanSignedCharZeroL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance seedJordanSignedDifferentialL : Differential L := ⟨laurentD⟩
local notation "x₀" => QuarticJet.x

/-- Laurent substitution followed by inclusion into the logarithm field. -/
def signedLaurent : L →ₐ[ℂ] E :=
  { coefficient.comp signedPull with
    commutes' := by
      intro a
      change coefficient (signedPull (algebraMap ℂ L a)) = _
      rw [signedPull_constant, coefficient_complex] }

theorem signedLaurent_apply (a : L) : signedLaurent a = coefficient (signedPull a) := rfl

/-- The quadratic pullback of the rational function field. -/
def signedMap : K →+* E := signedLaurent.toRingHom.comp (algebraMap K L)

theorem signedMap_apply (a : K) : signedMap a = signedLaurent (algebraMap K L a) := rfl

theorem signedMap_X : signedMap RatFunc.X = -(coefficient x₀)^2 := by
  have hx : algebraMap K L RatFunc.X = x₀ := by
    rw [← RatFunc.algebraMap_X]
    change (((Polynomial.X : ℂ[X]) : K) : L) = _
    rw [← RatFunc.coe_coe, Polynomial.coe_X]
    rfl
  rw [signedMap_apply, hx, signedLaurent_apply, signedPull_x, map_neg, map_pow]

theorem signedMap_constant (a : ℂ) : signedMap (algebraMap ℂ K a) = algebraMap ℂ E a := by
  have hk : algebraMap K L (algebraMap ℂ K a) = algebraMap ℂ L a := by
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
    change ((Polynomial.C a : K) : L) = algebraMap ℂ L a
    rw [← RatFunc.coe_coe, Polynomial.coe_C, PowerSeries.coe_C]
    exact (LaurentSeries.algebraMap_apply ℂ a).symm
  rw [signedMap_apply, hk, signedLaurent.commutes]

@[instance_reducible] def signedAlgebra : Algebra K E := signedMap.toAlgebra

attribute [local instance] signedAlgebra

theorem signedTower : @IsScalarTower ℂ K E (inferInstance : Algebra ℂ K).toSMul
    signedAlgebra.toSMul (inferInstance : Algebra ℂ E).toSMul :=
  IsScalarTower.of_algebraMap_eq fun a => (signedMap_constant a).symm

@[instance_reducible] def signedModule : Module K E := @Algebra.toModule K E _ _ signedAlgebra

attribute [local instance 2300] signedModule
@[instance_reducible] def signedSMul : SMul K E := signedAlgebra.toSMul
attribute [local instance 2301] signedSMul

theorem signedLaurent_smul (a : K) (f : L) :
    signedLaurent (a • f) = a • signedLaurent f := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  rfl

theorem two_x_ne : -(2 * coefficient x₀) ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero (by norm_num)
    ((map_ne_zero_iff _ coefficient.injective).mpr QuarticJet.x_ne))

/-- Ordinary derivative with respect to `z = -x²`. -/
def signedDerivative : Derivation ℤ E E := (-(2 * coefficient x₀))⁻¹ • logDerivative

@[instance_reducible] def signedDifferential : Differential E := ⟨signedDerivative⟩

attribute [local instance] signedDifferential

theorem signedLaurent_derivative (a : L) :
    signedDerivative (signedLaurent a) = signedLaurent (laurentD a) := by
  rw [signedDerivative, Derivation.smul_apply, smul_eq_mul, signedLaurent_apply,
    signedLaurent_apply, logDerivative, FormalLog.derivative_coefficient]
  change (-(2 * coefficient x₀))⁻¹ * coefficient (laurentD (signedPull a)) = _
  rw [signedPull_derivative, map_mul, map_neg, map_mul, map_ofNat, inv_mul_cancel_left₀ two_x_ne]

theorem signedMap_derivative (a : K) :
    signedDerivative (signedMap a) = signedMap (FifthComplex.parameter.deriv a) := by
  rw [signedMap_apply, signedLaurent_derivative, parameter_laurent]
  rfl

theorem signedDifferentialAlgebra : DifferentialAlgebra K E where
  deriv_algebraMap := signedMap_derivative

theorem signed_constants {a : E} (ha : signedDerivative a = 0) :
    ∃ c : ℂ, a = algebraMap ℂ E c := by
  rw [signedDerivative, Derivation.smul_apply, smul_eq_mul] at ha
  exact FormalLog.Constants.logarithm_constants _ ((mul_eq_zero.mp ha).resolve_left
    (inv_ne_zero two_x_ne))

theorem signedPull_emb (u : ℕ → ℂ) :
    signedPull (emb (PowerSeries.mk u)) =
      emb (PowerSeries.mk (fun n => if n % 2 = 0 then (-1 : ℂ) ^ (n/2) * u (n/2) else 0)) := by
  ext n
  by_cases hn : 2 ∣ n
  · obtain ⟨m,rfl⟩ := hn
    rw [signedPull_coeff]
    change (-1 : ℂ) ^ m * (PowerSeries.mk u : L).coeff m =
      ((PowerSeries.mk (fun k => if k % 2 = 0 then (-1 : ℂ) ^ (k/2) * u (k/2) else 0) : ℂ⟦X⟧) : L).coeff (2*m)
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    by_cases hm : m < 0
    · rw [if_pos hm, if_pos (by omega : 2*m < 0), mul_zero]
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    simp [Int.natAbs_mul, hm, show ¬ (2:ℤ) * ↑k < 0 by omega]
  · rw [signedPull_coeff_off _ _ hn]
    change (0 : ℂ) = ((PowerSeries.mk (fun k => if k % 2 = 0 then (-1 : ℂ) ^ (k/2) * u (k/2) else 0) : ℂ⟦X⟧) : L).coeff n
    rw [PowerSeries.coeff_coe]
    split
    · rfl
    · next hg =>
      rw [PowerSeries.coeff_mk, if_neg (by omega)]

theorem signedLaurent_emb (u : ℕ → ℂ) :
    signedLaurent (emb (PowerSeries.mk u)) =
      realize (constantSeries (fun n => if n % 2 = 0 then (-1 : ℂ) ^ (n/2) * u (n/2) else 0)) := by
  rw [signedLaurent_apply, signedPull_emb, realize_constant]
  rfl

end
end BinomialPowerSums.SeedJordan
