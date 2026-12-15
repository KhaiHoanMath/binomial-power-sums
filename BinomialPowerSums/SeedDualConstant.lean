import BinomialPowerSums.SeedDualRelations

/-! # Constancy of the pairing for two horizontal evaluations -/

namespace BinomialPowerSums.SeedDual

open TensorChains Module Finset PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries HahnSeries RatFunc Differential
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

attribute [local instance] constantsTower
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {r : ℕ} [NeZero r] {F : Type} [Field F] [Algebra K F]
local notation "t" => (emb PowerSeries.X)


theorem act_value (a : ℂ) (δ : Derivation ℤ F F)
    (φ : L →ₗ[K] F) (hp : ∀ x ∈ spanW a r, φ (laurentD x) = δ (φ x))
    (U : ℕ → Space ℂ r) (hu : ∀ f, pairing U f ∈ spanW a r) :
    act (algebraMap K F RatFunc.X • δ) (value φ U) = value φ (weight U) := by
  ext i j
  change algebraMap K F RatFunc.X * δ (φ (pairing U (coord i j))) =
    φ (pairing (weight U) (coord i j))
  rw [pairing_weight,← hp _ (hu _)]
  change _ = φ (t * laurentD _)
  rw [t_smul,map_smul,Algebra.smul_def]

theorem act_flux (a : ℂ) (hr : 2 ≤ r) (δ : Derivation ℤ F F)
    (φ : L →ₗ[K] F) (hp : ∀ x ∈ spanW a r, φ (laurentD x) = δ (φ x)) (k : ℕ) :
    act (algebraMap K F RatFunc.X • δ) (value φ (flux a r k)) = value φ (flux a r (k+1)) := by
  rw [flux_step,act_value a δ φ hp _ (flux_mem a hr k)]

theorem act_moments (a : ℂ) (hr : 2 ≤ r) (δ : Derivation ℤ F F)
    (φ : L →ₗ[K] F) (hp : ∀ x ∈ spanW a r, φ (laurentD x) = δ (φ x)) :
    act (algebraMap K F RatFunc.X • δ) (value φ (moments a r)) =
      lower F r (value φ (moments a r)) + value φ (flux a r r) := by
  rw [act_value a δ φ hp _ (moments_mem a hr),moments_weight,map_add,value_lower]

theorem value_initial (a : ℂ) (φ : L →ₗ[K] F) :
    value φ (flux a r 0) = algebraMap K F RatFunc.X •
      wrap (algebraMap K F (algebraMap ℂ K a)) r (value φ (moments a r)) := by
  rw [flux_zero,value_shift,value_wrap]

theorem raw_constant (a : ℂ) (hr : 2 ≤ r) (U : ℕ → Space ℂ r)
    (hu : ∀ n, (lower ℂ r ^ r) (U n) = reduced a r n)
    (δ : Derivation ℤ F F) (φ ψ : L →ₗ[K] F)
    (hp : ∀ x ∈ spanW a r, φ (laurentD x) = δ (φ x))
    (hq : ∀ x ∈ spanW a r, ψ (laurentD x) = δ (ψ x)) :
    δ (raw a U φ ψ) = 0 := by
  apply (mul_eq_zero.mp (show algebraMap K F RatFunc.X * δ (raw a U φ ψ) = 0 from ?_)).resolve_left
    ((map_ne_zero_iff _ (algebraMap K F).injective).mpr RatFunc.X_ne_zero)
  refine pair_constant (algebraMap K F RatFunc.X • δ) _ _
    (value φ (moments a r)) (value ψ (moments a r))
    (fun i => value φ (restore a U i)) (fun i => value φ (flux a r i))
    (fun i => value ψ (restore a U i)) (fun i => value ψ (flux a r i))
    ?_ (act_flux a hr δ φ hp) (act_flux a hr δ ψ hq) ?_ ?_
    (value_initial a φ) (value_initial a ψ)
    (act_moments a hr δ φ hp) (act_moments a hr δ ψ hq)
  · intro i
    rw [restore_step,map_add,value_lower]
  · rw [restore_top a U hu]
  · rw [restore_zero,← restore_formula,restore_top a U hu]

end
end BinomialPowerSums.SeedDual
