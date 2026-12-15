import BinomialPowerSums.SeedJordanRealization

/-!
# Euler differentiation and translation in the logarithm field

Realization intertwines the Taylor-logarithmic Euler operator with
`x ∂x`, where `∂x L = 1/x`. Translation of the logarithm by one
agrees with the differential automorphism of the logarithm field.
-/

namespace BinomialPowerSums.SeedJordan

open Polynomial FifthComplex QuarticJet.Frobenius PrimeJet CompanionJets
  SeedFactorialContinuation SeedScalarTaylorContinuation SeedJetEvaluation
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

local instance seedJordanEulerCharZeroL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance seedJordanEulerDifferentialL : Differential L := ⟨laurentD⟩
local notation "x₀" => QuarticJet.x
local notation "toField" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {f : LogSeries ℂ}

private theorem slice_delta (f : LogSeries ℂ) (i : ℕ) :
    slice i (delta f) = theta (slice i f) + ((i : ℂ⟦X⟧) + 1) * slice (i+1) f := by
  ext n
  rw [map_add, coeff_slice, coeff_theta, ← map_natCast (PowerSeries.C : ℂ →+* ℂ⟦X⟧),
    ← map_one PowerSeries.C, ← map_add PowerSeries.C, PowerSeries.coeff_C_mul,
    coeff_slice, coeff_slice]
  change (eulerAction X f n).coeff i = _
  simp only [eulerAction, X_comp, action_add, action_X, action_C, coeff_add, coeff_derivative,
    coeff_smul, smul_eq_mul]
  ring

theorem poly_delta (hf : Bounded f) :
    poly (delta f) = C x₀ * Differential.implicitDeriv (C x₀⁻¹) (poly f) := by
  ext i : 1
  have hp (p : L[X]) : (Differential.implicitDeriv (C x₀⁻¹) p).coeff i =
      laurentD (p.coeff i) + x₀⁻¹ * (p.coeff (i+1) * (i+1)) := by
    change _ = (p.coeff i)′ + _
    simp [Differential.implicitDeriv, Polynomial.coeff_derivative]
  rw [poly_coeff hf.delta, slice_delta, map_add, map_mul, map_add, map_natCast, map_one,
    coeff_C_mul, hp, poly_coeff hf, poly_coeff hf, deriv_emb, theta, map_mul,
    mul_add x₀, ← mul_assoc x₀ x₀⁻¹, mul_inv_cancel₀ QuarticJet.x_ne, one_mul,
    mul_comm (emb (slice (i+1) f))]
  rfl

theorem realize_delta (hf : Bounded f) :
    realize (delta f) = logEuler (realize f) := by
  rw [realize_eq, poly_delta hf, map_mul, RatFunc.algebraMap_C, realize_eq,
    logEuler, Derivation.smul_apply, smul_eq_mul, QuarticJet.Frobenius.logDerivative,
    FormalLog.derivative_polynomial]
  rfl

/-- A separable series with a single logarithmic polynomial. -/
def pureLog (u : ℕ → ℂ) (p : ℂ[X]) : LogSeries ℂ := fun n => u n • p

theorem bounded_pureLog (u : ℕ → ℂ) (p : ℂ[X]) : Bounded (pureLog u p) := by
  exact ⟨p.natDegree+1, fun n i hi => by
    rw [pureLog, coeff_smul, coeff_eq_zero_of_natDegree_lt hi, smul_zero]⟩

theorem sum_pureLog (hf : Bounded f) : ∃ k, f =
    ∑ i ∈ Finset.range k, pureLog (fun n => (f n).coeff i) (X ^ i) := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨k+1, ?_⟩
  funext n
  rw [Finset.sum_apply]
  simp only [pureLog, smul_eq_C_mul]
  exact (f n).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le
    (natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => hk n i hi.le)))

theorem poly_pureLog (u : ℕ → ℂ) (p : ℂ[X]) :
    poly (pureLog u p) = C (emb (PowerSeries.mk u)) * p.map (algebraMap ℂ L) := by
  ext i : 1
  rw [poly_coeff (bounded_pureLog u p), coeff_C_mul, coeff_map]
  have he : algebraMap ℂ L (p.coeff i) = emb (PowerSeries.C (p.coeff i)) :=
    (LaurentSeries.algebraMap_apply ℂ _).trans (PowerSeries.coe_C _).symm
  rw [he, ← map_mul]
  congr 1
  ext n
  rw [coeff_slice, pureLog, coeff_smul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
    smul_eq_mul]

private theorem turn_pureLog (u : ℕ → ℂ) (i : ℕ) :
    realize (turn 1 1 (pureLog u (X ^ i))) =
      FifthComplex.turn (realize (pureLog u (X ^ i))) := by
  have h : turn 1 1 (pureLog u (X ^ i)) = pureLog u ((X+1)^i) := by
    funext n
    rw [turn_apply, one_pow, one_smul, pureLog, pureLog, smul_comp, pow_comp, X_comp, map_one]
  rw [h, realize_eq, realize_eq, poly_pureLog, poly_pureLog, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.map_pow,
    Polynomial.map_X]
  simp only [map_mul, map_add, map_pow, map_one, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    FifthComplex.turn_apply]
  change coefficient (emb (PowerSeries.mk u)) * (logarithm + 1)^i =
    monodromy (coefficient (emb (PowerSeries.mk u))) * monodromy logarithm ^ i
  rw [monodromy_coefficient, monodromy_logarithm]

theorem realize_turn (hf : Bounded f) :
    realize (turn 1 1 f) = FifthComplex.turn (realize f) := by
  obtain ⟨k, he⟩ := sum_pureLog hf
  rw [he, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => turn_pureLog _ i)

end
end BinomialPowerSums.SeedJordan
