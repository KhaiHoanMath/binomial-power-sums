import BinomialPowerSums.DeformedSummation
import BinomialPowerSums.HarmonicCoefficient
import BinomialPowerSums.OrdinaryCubes

/-! # The secondary solution of the classical Franel recurrence

The explicit cubic certificate below applies at every index to both the
constant and second deformation coefficients. Thus the normalized secondary
solution has its prescribed initial values in the actual recurrence.
-/

namespace BinomialPowerSums.Franel

open Polynomial Finset Companions DeformationBridge Telescoping

noncomputable section

private def symbol (a : ℚ) (j : ℕ) : ℚ[X] := (X+C (a/2))^3 * (X-C (1/2:ℚ))^j

private theorem cubic_certificate (a : ℚ) :
    (a^2*(a*(a-1))^3) • (1:ℚ[X]) -
      ((7*a^2-7*a+2)*(a-1)^3) • falling (a/2) 3 1 -
      (8*(a-1)^2) • falling (a/2) 3 2 =
    (-6*(a-1)^3*(4*a-3)) • symbol a 1 + (-8*(a-1)^2) • symbol a 3 +
      (36*(a-1)^3) • X^5 + (2*(a-1)^3*(32*a^2-47*a+10)) • X^3 +
      (3*a^2*(a-1)^3*(13*a^2-30*a+20)/4) • X := by
  apply Polynomial.funext
  intro x
  simp [falling, symbol, Finset.prod_range_succ, Polynomial.smul_eq_C_mul]
  ring

/-- Franel's three-term identity holds for the second deformation coefficient
at every nonnegative forward index. -/
theorem ordinaryCompanion_three_step (n : ℕ) :
    ((n:ℚ)+2)^2 * ordinaryCompanion 3 1 (n+2) =
      (7*(n:ℚ)^2+21*n+16)*ordinaryCompanion 3 1 (n+1) + 8*((n:ℚ)+1)^2*ordinaryCompanion 3 1 n := by
  let N := n+2
  let L := DeformedRows.row 1 3 2 N
  have hfall (j : ℕ) (hj : j ≤ N) : L (falling ((N:ℚ)/2) 3 j) =
      (N.descFactorial j : ℚ)^3 * ordinaryCompanion 3 1 (N-j) := by
    have h := lower_falling 1 3 2 N j (by norm_num) (by decide) (by decide) (by simp) hj
    rw [restore 1 3 2 N (by norm_num) (by decide) (by simp)] at h
    simpa only [L, DeformedRows.row_one, ordinaryCompanion, ordinarySeries] using h
  have hsym (j : ℕ) (hj : Odd j) : L (symbol N j) = 0 := by
    have h := lower_symbol 1 3 2 N j (by norm_num) (by decide) (by decide) (by simp)
      (by simp [hj.neg_one_pow]) (show 0 < N by dsimp [N]; omega)
    rw [restore 1 3 2 N (by norm_num) (by decide) (by simp)] at h
    exact h
  have hodd (j : ℕ) (hj : Odd j) : L (X^j) = 0 :=
    DeformedRows.odd_monomial_zero 1 3 2 N j (by norm_num) (by simp [hj.neg_one_pow]) (by decide)
  have h₁ : L 1 = ordinaryCompanion 3 1 N := by
    simp only [L, DeformedRows.row_one, ordinaryCompanion, ordinarySeries]
  have h := congrArg L (cubic_certificate N)
  simp only [map_sub, map_add, map_smul, smul_eq_mul, h₁, hfall 1 (by dsimp [N]; omega),
    hfall 2 (by dsimp [N]; omega), hsym 1 (by decide), hsym 3 (by decide),
    hodd 5 (by decide), hodd 3 (by decide), show L X = 0 by simpa using hodd 1 (by decide),
    mul_zero, add_zero] at h
  dsimp [N] at h
  simp only [Nat.add_sub_cancel, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one] at h
  have hfactor : (((n:ℚ)+2)*((n:ℚ)+1))^3 ≠ 0 := by positivity
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (((n:ℚ)+2)*((n:ℚ)+1))^3 * (((n:ℚ)+2)^2 * ordinaryCompanion 3 1 (n+2) -
    ((7*(n:ℚ)^2+21*n+16)*ordinaryCompanion 3 1 (n+1) + 8*((n:ℚ)+1)^2*ordinaryCompanion 3 1 n)) = 0 from ?_)).resolve_left hfactor
  linear_combination h

/-- Zagier's secondary coefficient sequence normalized by `v₀=0, v₁=1`. -/
def secondary (n : ℕ) : ℚ := ordinaryCompanion 3 1 n / 12

@[simp] theorem secondary_zero : secondary 0 = 0 := by
  have h := ordinaryCompanion_one_harmonic 3 0
  norm_num [harmonic, harmonicSquare] at h
  unfold secondary
  linarith

@[simp] theorem secondary_one : secondary 1 = 1 := by
  have h := ordinaryCompanion_one_harmonic 3 1
  norm_num [harmonic, harmonicSquare, reciprocalWeight, Finset.sum_range_succ] at h
  unfold secondary
  linarith

theorem secondary_step (n : ℕ) : ((n:ℚ)+2)^2 * secondary (n+2) =
    (7*(n:ℚ)^2+21*n+16)*secondary (n+1) + 8*((n:ℚ)+1)^2*secondary n := by
  unfold secondary
  linear_combination ordinaryCompanion_three_step n / 12

/-- Every solution of the classical recurrence is determined by its two
initial values; the normalized secondary and the Franel sum give the formula. -/
theorem solution_formula (u : ℕ → ℚ)
    (h : ∀ n : ℕ, ((n:ℚ)+2)^2*u (n+2) = (7*(n:ℚ)^2+21*n+16)*u (n+1) + 8*((n:ℚ)+1)^2*u n)
    (n : ℕ) : u n = u 0 * (ordinary 3 n : ℚ) + (u 1-2*u 0)*secondary n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more n h₀ h₁ =>
    have hf := ordinary_three_step n
    have hc : ((n:ℚ)+2)^2*(ordinary 3 (n+2):ℚ) =
        (7*(n:ℚ)^2+21*n+16)*(ordinary 3 (n+1):ℚ) + 8*((n:ℚ)+1)^2*(ordinary 3 n:ℚ) := by exact_mod_cast hf
    apply mul_left_cancel₀ (by positivity : ((n:ℚ)+2)^2 ≠ 0)
    rw [h, h₀, h₁]
    linear_combination -(u 0)*hc - (u 1-2*u 0)*secondary_step n

end

end BinomialPowerSums.Franel
