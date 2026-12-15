import BinomialPowerSums.OrdinarySecondDigitProjective
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Nonconstant coordinates of distinct ordinary exponents

An Euler Wronskian vanishes only for proportional rational series.
This gives independence for one arbitrary nonconstant rational
function of the normalized companion series at each exponent.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset PowerSeries AperyConstants PrimeJet
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "L" => LaurentSeries ℂ

private theorem first_index {f g : ℚ⟦X⟧} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : slope f g = 0) : f.order.toNat = g.order.toNat := by
  let a := f.order.toNat
  let b := g.order.toNat
  have he := congrArg (coeff (a+b)) h
  rw [slope,map_sub,map_zero,coeff_mul,coeff_mul,← sum_sub_distrib,
    sum_eq_single_of_mem (a,b) (HasAntidiagonal.mem_antidiagonal.mpr rfl)] at he
  · rw [coeff_euler,coeff_euler] at he
    have hh : ((a:ℚ)-b) * (coeff a f * coeff b g) = 0 := by linear_combination he
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right
      (mul_ne_zero (coeff_order hf) (coeff_order hg)))
  · rintro ⟨i,j⟩ hij hne
    have hij' : i+j=a+b := HasAntidiagonal.mem_antidiagonal.mp hij
    have hl : i < a ∨ j < b := by
      by_contra! hn
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rcases hl with hl|hl
    · simp [coeff_euler, coeff_of_lt_order_toNat i (φ:=f) hl]
    · simp [coeff_euler, coeff_of_lt_order_toNat j (φ:=g) hl]

theorem slope_ne {f g : ℚ⟦X⟧} (hg : g ≠ 0) (hne : ∀ q : ℚ, f ≠ q • g) :
    slope f g ≠ 0 := by
  intro h
  let b := g.order.toNat
  let q := coeff b f / coeff b g
  have hn : f - C q * g ≠ 0 := sub_ne_zero.mpr (by
    rw [← PowerSeries.smul_eq_C_mul]; exact hne q)
  have hz : slope (f-C q*g) g = 0 := by
    have he (x y : ℚ⟦X⟧) : euler (x-y) = euler x - euler y := by
      simp [euler,mul_sub]
    rw [slope,he,euler_mul,show euler (C q) = 0 by simp [euler]]
    unfold slope at h
    linear_combination h
  have hc := coeff_order hn
  rw [first_index hn hg hz,map_sub,coeff_C_mul] at hc
  exact hc (sub_eq_zero.mpr (div_mul_cancel₀ (coeff b f) (coeff_order hg)).symm)


/-- At each distinct exponent one can use any nonconstant rational
expression in the entire list of ratios at that exponent, without a
common-weight restriction on its numerator or denominator. -/
theorem coordinates {ι : Type*} {e : ι → ℕ}
    (he : Function.Injective e) (hr : ∀ i,3 ≤ e i) (f g : ι → ℚ⟦X⟧)
    (hf : ∀ i, f i ∈ Algebra.adjoin ℚ (Set.range (ratio (e i))))
    (hg : ∀ i, g i ∈ Algebra.adjoin ℚ (Set.range (ratio (e i))))
    (hd : ∀ i,g i ≠ 0) (hne : ∀ i, ∀ q : ℚ,f i ≠ q • g i) :
    AlgebraicIndependent (field seeds) (fun i ↦ (liftQ (f i) : L) / (liftQ (g i) : L)) :=
  projective he hr f g hf hg (fun i ↦ slope_ne (hd i) (hne i))

end
end BinomialPowerSums.Coincident.DigitTangent
