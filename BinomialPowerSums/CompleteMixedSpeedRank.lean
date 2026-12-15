import BinomialPowerSums.CompleteMixedVelocity
import BinomialPowerSums.CompleteMixedExchange

/-!
# A linear criterion for ordinary harmonic rows and first companions

A finite linear test of two weight-one series per label suffices for
the algebraic independence of the harmonic corrections together with
the first companion ratios over all seed derivatives.
-/

namespace BinomialPowerSums.CompleteMixed

open Finset MvPolynomial Coincident DigitTangent HarmonicDigits PrimeJet AperyConstants
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 500000

variable {ι : Type*}

def velocities₁ (e : ι → ℕ) (z : ι × Bool) :=
  if z.2 then firstSlope (e z.1) else normalized (e z.1)

def coordinates₁ (e : ι → ℕ) (z : ι × Bool) :=
  if z.2 then ratio (e z.1) 1 else normalized (e z.1)

private def tangents₁ [DecidableEq ι] (e : ι → ℕ) (z : ι × Bool) (i : ι) :=
  if i = z.1 then
    if z.2 then euler (ratio (e z.1) 1) else logSpeed (e z.1)
  else 0

private theorem laws [Fintype ι] [DecidableEq ι]
    (e : ι → ℕ) (hr : ∀ i, 3 ≤ e i) (z : ι × Bool) :
    DigitTangent.Law e (if z.2 then 2 else 1) (coordinates₁ e z) (tangents₁ e z) := by
  rcases z with ⟨i,_|_⟩
  · exact DigitTangent.Law.harmonic i (by have := hr i; omega)
  · exact DigitTangent.Law.quotient i (by have := hr i; omega) 2

theorem independent_velocities (e : ι → ℕ) (hr : ∀ i,3 ≤ e i)
    (h : LinearIndependent ℚ (velocities₁ e)) :
    AlgebraicIndependent ℚ (velocities₁ e) := by
  have hL := digit_independent_of_linearIndependent _ (fun i ↦ ?_) h
  · let mixedRatTower := IsScalarTower.of_algebraMap_eq
      (R:=ℚ) (S:=field seeds) (A:=LaurentSeries ℂ)
      fun q ↦ ((algebraMap (field seeds) (LaurentSeries ℂ)).map_rat_algebraMap q).symm
    let φ : ℚ⟦X⟧ →ₐ[ℚ] LaurentSeries ℂ :=
      { rationalLift with commutes' := rationalLift.map_rat_algebraMap }
    exact AlgebraicIndependent.of_comp φ
      (hL.restrictScalars (algebraMap ℚ (field seeds)).injective)
  · rcases i with ⟨i,_|_⟩
    · exact (normalized_digitLaw (e i) (by have := hr i; omega)).eventual
    · exact firstSlope_law (r:=e i) (by have := hr i; omega)

local notation "E" => field seeds
theorem first_coordinates [Fintype ι] (e : ι → ℕ) (hr : ∀ i,3 ≤ e i)
    (he : Function.Injective e) (h : LinearIndependent ℚ (velocities₁ e)) :
    AlgebraicIndependent E (fun i ↦ rationalLift (coordinates₁ e i)) := by
  classical
  apply finite_transfer (x:=coordinates₁ e) _ (laws e hr)
  refine slope_exchange (coordinates₁ e) (fun i ↦ firstSlope (e i)) ?_ ?_
  · convert independent_velocities e hr h using 1
    funext z
    cases z with
    | mk i b => cases b <;> rfl
  intro P hp i
  have hh := congrFun (DigitTangent.direction_zero he hr (laws e hr) P hp) i
  rw [DigitTangent.direction,Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ _)] at hh
  · simp only [Fintype.sum_bool,tangents₁,if_true,Bool.false_eq_true,if_false,Pi.zero_apply] at hh
    have hn : logSpeed (e i) ≠ 0 :=
      fun h0 ↦ one_ne_zero ((logSpeed_constant (e i)).symm.trans (by rw [h0,map_zero]))
    apply mul_right_cancel₀ hn
    rw [add_mul,mul_assoc,firstSlope_eq,zero_mul,add_comm]
    exact hh
  · intro j _ hj
    simp [tangents₁,hj.symm]

end
end BinomialPowerSums.CompleteMixed
