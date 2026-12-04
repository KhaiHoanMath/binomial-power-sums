import BinomialPowerSums.Companions
import BinomialPowerSums.Denominators
import BinomialPowerSums.Grade

/-! # Denominator grade of finite companion sums

The upper grade bound is unconditional for both deformations. The lower bound
in `Grade` uses prime-index witnesses.
-/

namespace BinomialPowerSums

open Companions Finset

theorem den_sum_dvd {ι : Type*} (s : Finset ι) (v : ι → ℚ) (D : ℕ)
    (h : ∀ i ∈ s, (v i).den ∣ D) : (∑ i ∈ s, v i).den ∣ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Rat.add_den_dvd_lcm _ _).trans
      (Nat.lcm_dvd (h _ (mem_insert_self _ _)) (ih (fun j hj ↦ h j (mem_insert_of_mem hj))))

theorem den_dvd_of_clear (x : ℚ) (m : ℕ) (h : ∃ z : ℤ, (m : ℚ)*x = z) :
    x.den ∣ m := by
  have h' : ∃ z : ℤ, x * ((m : ℤ) : ℚ) = z := by simpa [mul_comm] using h
  exact Int.natCast_dvd_natCast.mp ((integral_mul_iff_den_dvd x (m : ℤ)).mp h')

/-- A single common factor clears all rational coefficients of a companion
combination. Each individual denominator divides its corresponding lcm power. -/
theorem grade_of_weighted_sum (u : ℕ → ℕ → ℚ) (c : ℕ → ℚ) (J b : ℕ) (hb : 0 < b)
    (h : ∀ j n, (u j n).den ∣ Nat.lcmUpto (b*n) ^ (2*j)) :
    HasDenominatorGrade (fun n ↦ ∑ j ∈ range (J+1), c j * u j n) (2*J) := by
  let C := ∏ j ∈ range (J+1), (c j).den
  have hC : 0 < C := Finset.prod_pos fun j _ ↦ (c j).den_pos
  refine ⟨b, C, hb, hC, fun n ↦ den_sum_dvd _ _ _ fun j hj ↦ ?_⟩
  have hj' : j ≤ J := by simpa using hj
  have hc : (c j).den ∣ C := Finset.dvd_prod_of_mem _ hj
  have h1 := hc.trans (dvd_pow_self C (Nat.succ_ne_zero n))
  have h2 := (h j n).trans (pow_dvd_pow _ (show 2*j ≤ 2*J by omega))
  rw [mul_comm (Nat.lcmUpto _ ^ _)]
  exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul h1 h2)

/-- Grade at most `2J` for arbitrary rational combinations of the ordinary companions. -/
theorem ordinary_companion_sum_grade (r J : ℕ) (c : ℕ → ℚ) :
    HasDenominatorGrade
      (fun n ↦ ∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) (2*J) := by
  apply grade_of_weighted_sum _ c J 1 (by decide)
  intro j n
  rw [one_mul]
  apply den_dvd_of_clear
  simpa using ordinaryCompanion_integral r j n

/-- Grade at most `2J` for arbitrary rational combinations of the alternating companions. -/
theorem alternating_companion_sum_grade (r J : ℕ) (c : ℕ → ℚ) :
    HasDenominatorGrade
      (fun n ↦ ∑ j ∈ range (J+1), c j * alternatingCompanion r j n) (2*J) := by
  apply grade_of_weighted_sum _ c J 2 (by decide)
  intro j n
  apply den_dvd_of_clear
  simpa using alternatingCompanion_integral r j n

end BinomialPowerSums
