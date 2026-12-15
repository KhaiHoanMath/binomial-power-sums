import BinomialPowerSums.SeedRamifiedFunctionals
import BinomialPowerSums.SeedRamifiedRotation
import BinomialPowerSums.GeometricObstructionSeeds

/-! # Differential fields on rescaled cyclic covers

Use the Laurent variable of a given solution field, allowing a constant
rotation relative to the standard cover `z = t^e`. The logarithm is
formal. Rotation acts on the Laurent coefficients only, so it preserves
the logarithmic degree.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

open Polynomial
local notation "E" => QuarticJet.Frobenius.LogField
local notation "inc" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {e b n : ℕ} {he : 0 < e} {c : ℂ} {hc : c ≠ 0}

/-- Evaluate a polynomial in the formal logarithm after undoing the rotation. -/
def evaluate (hc : c ≠ 0) : L[X] →+* E :=
  (inc).comp (Polynomial.mapRingHom (rotate hc).symm.toRingHom)

theorem evaluate_injective (hc : c ≠ 0) : Function.Injective (evaluate hc) :=
  (RatFunc.algebraMap_injective L).comp
    (Polynomial.map_injective (rotate hc).symm.toRingHom (rotate hc).symm.injective)

theorem evaluate_C (hc : c ≠ 0) (a : L) : evaluate hc (C a) =
    coefficient ((rotate hc).symm a) := by
  change inc ((C a).map (rotate hc).symm.toRingHom) = _
  rw [Polynomial.map_C,
    RatFunc.algebraMap_C]
  rfl

theorem rotate_polynomial (hc : c ≠ 0) (p : L[X])
    (hp : ∀ k, b ≤ k → p.coeff k = 0) :
    ∃ q : L[X], evaluate hc q = inc p ∧ ∀ k, b ≤ k → q.coeff k = 0 := by
  refine ⟨p.map (rotate hc).toRingHom,?_,fun k hk => ?_⟩
  · change inc ((p.map (rotate hc).toRingHom).map (rotate hc).symm.toRingHom) = _
    rw [Polynomial.map_map]
    congr 1
    have h : (rotate hc).symm.toRingHom.comp (rotate hc).toRingHom = RingHom.id L := by
      ext a : 1
      exact (rotate hc).symm_apply_apply a
    rw [h,Polynomial.map_id]
  · rw [Polynomial.coeff_map,hp _ hk,map_zero]

/-- The Euler operator on a polynomial in the formal logarithm. -/
def total (p : L[X]) : L[X] := C x * Differential.implicitDeriv (C x⁻¹) p

theorem total_coeff (p : L[X]) (k : ℕ) :
    (total p).coeff k = x * (p.coeff k)′ + (k+1 : L) * p.coeff (k+1) := by
  have hp : (Differential.implicitDeriv (C x⁻¹) p).coeff k =
      (p.coeff k)′ + x⁻¹ * (p.coeff (k+1) * (k+1)) := by
    simp [Differential.implicitDeriv, Polynomial.coeff_derivative]
  rw [total,coeff_C_mul,hp,mul_add,← mul_assoc x x⁻¹,mul_inv_cancel₀ x_ne,one_mul,mul_comm _ ((k : L)+1)]

theorem evaluate_total (hc : c ≠ 0) (p : L[X]) :
    evaluate hc (total p) = coefficient x * QuarticJet.Frobenius.logDerivative (evaluate hc p) := by
  let ρ := (rotate hc).symm.toRingHom
  have hh (a : L) : ρ (x * a′) = x * (ρ a)′ := by
    apply (rotate hc).injective
    rw [rotate_euler]
    simp [ρ]
  have h : (total p).map ρ = total (p.map ρ) := by
    apply Polynomial.ext
    intro k
    rw [coeff_map,total_coeff,map_add,hh,map_mul,map_add,map_natCast,map_one,
      total_coeff,coeff_map,coeff_map]
  change inc ((total p).map ρ) = coefficient x * QuarticJet.Frobenius.logDerivative (inc (p.map ρ))
  rw [h,total,map_mul,RatFunc.algebraMap_C,realization_derivative]
  rfl

variable [Algebra QK E] [Differential E]

/-- The scalar and chain-rule identities on the given differential extension. -/
structure IsCover (he : 0 < e) (hc : c ≠ 0) : Prop where
  scalar : ∀ a : QK, algebraMap QK E a = evaluate hc (C (pull he (baseMap a)))
  chain : ∀ y : E, (e : E) * (algebraMap QK E z * y′) =
    coefficient x * QuarticJet.Frobenius.logDerivative y

/-- On a cover, ordinary differentiation preserves the allowed log degree. -/
theorem IsCover.derivative (h : IsCover he hc) (p : L[X]) (hp : ∀ k, b ≤ k → p.coeff k = 0) :
    ∃ q : L[X], evaluate hc q = (evaluate hc p)′ ∧ ∀ k, b ≤ k → q.coeff k = 0 := by
  let a := ((e : QK)*z)⁻¹
  refine ⟨C (pull he (baseMap a)) * total p,?_,fun k hk => ?_⟩
  · rw [map_mul,← h.scalar,evaluate_total,← h.chain]
    unfold a
    rw [map_inv₀,map_mul,map_natCast,← mul_assoc (e : E),
      inv_mul_cancel_left₀ (mul_ne_zero (by exact_mod_cast he.ne')
        ((algebraMap QK E).injective.ne RatFunc.X_ne_zero |>.trans_eq (map_zero _)))]
  · rw [coeff_C_mul,total_coeff,hp k hk,hp _ (by omega),map_zero,mul_zero,mul_zero,add_zero,mul_zero]

theorem IsCover.constants (h : IsCover he hc) (a : E) (ha : a′ = 0) :
    ∃ d : ℂ, a = algebraMap ℂ E d := by
  have ht := h.chain a
  rw [ha,mul_zero,mul_zero] at ht
  have hd := (mul_eq_zero.mp ht.symm).resolve_left
    ((map_ne_zero_iff _ coefficient.injective).mpr x_ne)
  exact FormalLog.Constants.logarithm_constants a hd

end
end BinomialPowerSums.GeometricObstruction.Ramified
