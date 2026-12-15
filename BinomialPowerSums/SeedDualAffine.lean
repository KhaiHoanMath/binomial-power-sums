import BinomialPowerSums.SeedDualSimple
import BinomialPowerSums.SeedConifoldLocal

/-! # Independent unbranched solutions inside a local differential field -/

namespace BinomialPowerSums.SeedDual

open PeriodSubquotient ComplexSeed SeedGalois
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {F : Type} [Field F] [Algebra ℂ F] [Differential F]

theorem injective_taylor (ι : ℂ⟦X⟧ →ₐ[ℂ] F)
    (hι : ∀ p : ℂ⟦X⟧, ι (PowerSeries.derivative ℂ p) = (ι p)′) :
    Function.Injective ι := by
  have h : ι PowerSeries.X ≠ 0 := by
    intro hz
    have hd := hι PowerSeries.X
    rw [PowerSeries.derivative_X,map_one,hz,map_zero] at hd
    exact one_ne_zero hd
  intro a b hab
  by_contra hne
  let p := a-b
  have hp : p ≠ 0 := sub_ne_zero.mpr hne
  have he : ι p = 0 := by rw [show p = a-b from rfl,map_sub,hab,sub_self]
  have hu := (PowerSeries.isUnit_divided_by_X_pow_order hp).map ι
  exact mul_ne_zero (pow_ne_zero p.order.toNat h) hu.ne_zero (by
    rw [← map_pow,← map_mul,PowerSeries.X_pow_order_mul_divXPowOrder,he])

variable [Algebra K F]

theorem fixed_solutions (d : ℕ) (σ : automorphisms F) (ι : ℂ⟦X⟧ →ₐ[ℂ] F)
    (hι : ∀ p : ℂ⟦X⟧, ι (PowerSeries.derivative ℂ p) = (ι p)′)
    (hfix : ∀ p, σ.val (ι p) = ι p)
    (P : Fin (d+2) → ℂ⟦X⟧)
    (h0 : PowerSeries.constantCoeff (P (Fin.last (d+1))) = 0)
    (h1 : PowerSeries.coeff 1 (P (Fin.last (d+1))) ≠ 0)
    (R : Fin (d+2) → K) (hR : ∀ j, ι (P j) = algebraMap K F (R j)) :
    ∃ y : Fin d → F, LinearIndependent ℂ y ∧ (∀ i, σ.val (y i) = y i) ∧
      ∀ i, (∑ j, algebraMap K F (R j) * Differential.deriv^[j.val] (y i)) = 0 := by
  obtain ⟨y,hi,hy⟩ := simple_zero d P h0 h1
  have hD (f) (k : ℕ) : ι ((PowerSeries.derivative ℂ)^[k] f) = Differential.deriv^[k] (ι f) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hι,ih]
  refine ⟨fun i => ι (y i), hi.map' ι.toLinearMap
    (LinearMap.ker_eq_bot.mpr (injective_taylor ι hι)), fun _ => hfix _, fun i => ?_⟩
  simpa only [map_sum,map_mul,hR,hD,map_zero] using congrArg ι (hy i)

end
end BinomialPowerSums.SeedDual
