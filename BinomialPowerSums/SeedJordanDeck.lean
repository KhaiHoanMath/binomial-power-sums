import BinomialPowerSums.SeedJordanEuler
import BinomialPowerSums.SeedRamifiedLaurent

/-!
# The quadratic cover of the Laurent field

At the coefficient level the substitution `z = -x²` first applies the
sign character of ℤ and then doubles the exponents. We also construct
the deck involution on all Laurent series, including their principal
parts, and check the chain rule.
-/

namespace BinomialPowerSums.SeedJordan

open FifthComplex PrimeJet CompanionJets GeometricObstruction.Ramified
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

local instance seedJordanDeckCharZeroL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance seedJordanDeckDifferentialL : Differential L := ⟨laurentD⟩
local notation "x₀" => QuarticJet.x
local notation "twoPos" => (show 0 < (2 : ℕ) by decide)

private def twist (a : L) : L where
  coeff n := (-1 : ℂ) ^ n * a.coeff n
  isPWO_support' := a.isPWO_support.mono (by
    intro n hn
    exact (HahnSeries.mem_support a n).mpr (fun h => hn (by simp [h])))

private theorem twist_coeff (a : L) (n : ℤ) :
    (twist a).coeff n = (-1 : ℂ) ^ n * a.coeff n := rfl

private theorem twist_support (a : L) : (twist a).support = a.support := by
  ext n
  rw [HahnSeries.mem_support, HahnSeries.mem_support, twist_coeff]
  simp [zpow_ne_zero n (by simp : (-1 : ℂ) ≠ 0)]

private theorem twist_mul (a b : L) : twist (a*b) = twist a * twist b := by
  ext n
  rw [twist_coeff,HahnSeries.coeff_mul,HahnSeries.coeff_mul,Finset.mul_sum]
  apply Finset.sum_congr
  · ext ij
    simp only [Finset.mem_antidiagonal, twist_support]
  · intro ij hij
    rw [twist_coeff, twist_coeff, ← (Finset.mem_antidiagonal.mp hij).2.2,
      zpow_add₀ (by simp : (-1 : ℂ) ≠ 0)]
    ring

private theorem twist_twice (a : L) : twist (twist a) = a := by
  ext n
  rw [twist_coeff, twist_coeff, ← mul_assoc, ← mul_zpow]
  simp

/-- Coefficientwise action of the nontrivial deck transformation. -/
def deck : L ≃+* L where
  toFun := twist
  invFun := twist
  left_inv := twist_twice
  right_inv := twist_twice
  map_mul' := twist_mul
  map_add' a b := by ext n; rw [twist_coeff, HahnSeries.coeff_add, HahnSeries.coeff_add,
    twist_coeff, twist_coeff, mul_add]

theorem deck_coeff (a : L) (n : ℤ) :
    (deck a).coeff n = (-1 : ℂ) ^ n * a.coeff n := rfl

theorem deck_constant (a : ℂ) : deck (algebraMap ℂ L a) = algebraMap ℂ L a := by
  ext n
  rw [deck_coeff, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  split
  · next he => rw [he, zpow_zero, one_mul]
  · rw [mul_zero]

theorem deck_x : deck x₀ = -x₀ := by
  ext n
  rw [deck_coeff, HahnSeries.coeff_neg,
    show x₀ = HahnSeries.single 1 1 by exact PowerSeries.coe_X, HahnSeries.coeff_single]
  split
  · next he => rw [he, zpow_one, mul_one]
  · rw [mul_zero, neg_zero]

theorem deck_euler (a : L) : x₀ * (deck a)′ = deck (x₀ * a′) := by
  ext n
  rw [euler_coeff, deck_coeff, deck_coeff, euler_coeff]
  ring

theorem deck_derivative (a : L) : (deck a)′ = -deck a′ := by
  apply mul_left_cancel₀ QuarticJet.x_ne
  rw [deck_euler, map_mul, deck_x]
  ring

/-- Laurent substitution `z ↦ -x²`. -/
def signedPull : L →+* L := (pull twoPos).comp deck.toRingHom

theorem signedPull_coeff (a : L) (n : ℤ) :
    (signedPull a).coeff (2*n) = (-1 : ℂ) ^ n * a.coeff n := by
  change (pull twoPos (deck a)).coeff (2*n) = _
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), pull_coeff]
  exact deck_coeff a n

theorem signedPull_coeff_off (a : L) (n : ℤ) (hn : ¬ 2 ∣ n) :
    (signedPull a).coeff n = 0 :=
  pull_coeff_off twoPos (deck a) n (by simpa only [Nat.cast_ofNat] using hn)

theorem signedPull_constant (a : ℂ) :
    signedPull (algebraMap ℂ L a) = algebraMap ℂ L a := by
  ext n
  by_cases hn : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [signedPull_coeff, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single, HahnSeries.coeff_single]
    by_cases hm : m = 0 <;> simp [hm]
  · rw [signedPull_coeff_off _ _ hn, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by rintro rfl; exact hn (dvd_zero _))]

theorem signedPull_x : signedPull x₀ = -x₀^2 := by
  change pull twoPos (deck x₀) = _
  rw [deck_x, map_neg, pull_parameter,
    show x₀ = HahnSeries.single 1 1 by exact PowerSeries.coe_X, HahnSeries.single_pow]
  norm_num

theorem deck_signedPull (a : L) : deck (signedPull a) = signedPull a := by
  ext n
  rw [deck_coeff]
  by_cases hn : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [zpow_mul]
    norm_num
  · rw [signedPull_coeff_off _ _ hn, mul_zero]

theorem signedPull_euler (a : L) : x₀ * (signedPull a)′ = 2 * signedPull (x₀ * a′) := by
  change x₀ * (pull twoPos (deck a))′ = 2 * pull twoPos (deck (x₀ * a′))
  rw [pull_euler, Nat.cast_ofNat, deck_euler]

theorem signedPull_derivative (a : L) :
    laurentD (signedPull a) = -(2 * x₀) * signedPull (laurentD a) := by
  apply mul_left_cancel₀ QuarticJet.x_ne
  change x₀ * (signedPull a)′ = x₀ * (-(2 * x₀) * signedPull a′)
  rw [signedPull_euler, map_mul, signedPull_x]
  ring

end
end BinomialPowerSums.SeedJordan
