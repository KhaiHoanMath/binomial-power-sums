import BinomialPowerSums.RowSpecialization
import BinomialPowerSums.Companions

/-!
# Applying the same row certificate to deformed binomial moments

The algebraic steps depend only on the two one-step row identities and odd
moment vanishing. They are independent of the deformation degree, so each
admissible coefficient inherits the same operator.
-/

namespace BinomialPowerSums.DeformationBridge

open Polynomial Finset Telescoping
open scoped BigOperators

noncomputable section

/-- Restore the even powers after compression. -/
def compressed (L : Polynomial ℚ →ₗ[ℚ] ℚ) : Polynomial ℚ →ₗ[ℚ] ℚ :=
  L.comp (expand ℚ 2).toLinearMap

private theorem project_coeff (P : Polynomial ℚ) (k : ℕ) :
    (expand ℚ 2 (contract 2 P)).coeff k = if 2 ∣ k then P.coeff k else 0 := by
  rw [coeff_expand (by decide : 0 < 2)]
  split_ifs with hk
  · rw [coeff_contract (by decide : 2 ≠ 0), Nat.div_mul_cancel hk]
  · rfl

/-- Every linear functional that kills odd powers commutes with projection
to the even summands. -/
theorem compressed_contract (L : Polynomial ℚ →ₗ[ℚ] ℚ)
    (hodd : ∀ j, Odd j → L (X^j) = 0) (P : Polynomial ℚ) :
    compressed L (contract 2 P) = L P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [contract_add (by decide : 2 ≠ 0), map_add, hp, hq]
  | monomial j a =>
    have hproj : expand ℚ 2 (contract 2 (monomial j a)) =
        if 2 ∣ j then monomial j a else 0 := by
      ext k
      rw [project_coeff]
      by_cases he : k = j
      · subst k; split_ifs <;> simp
      · by_cases hj : 2 ∣ j <;> by_cases hk : 2 ∣ k <;> simp [hj, hk, coeff_monomial, Ne.symm he]
    change L (expand ℚ 2 (contract 2 (monomial j a))) = _
    rw [hproj]
    by_cases hj : 2 ∣ j
    · rw [if_pos hj]
    · have ho : Odd j := Nat.odd_iff.mpr (by omega)
      rw [if_neg hj, map_zero, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, hodd j ho,
        smul_zero]

abbrev S := PowerSeries ℚ

/-- The falling-factorial row multiplier as a polynomial function of a
formal power series argument. -/
def fallingValue (N j r : ℕ) (x : S) : S :=
  (∏ l ∈ range j, (PowerSeries.C ((N:ℚ)/2-l) - x))^r

theorem eval_falling (N j r : ℕ) (x : S) :
    (falling ((N:ℚ)/2) r j).eval₂ PowerSeries.C x = fallingValue N j r x := by
  simp only [falling, fallingValue, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X]

private theorem fallingValue_step (N j r : ℕ) (x : S) :
    fallingValue (N+1) (j+1) r x =
      (PowerSeries.C (((N:ℚ)+1)/2)-x)^r *
        fallingValue N j r (x+PowerSeries.C (1/2 : ℚ)) := by
  unfold fallingValue
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, mul_pow]
  rw [mul_comm]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  rw [show ((N:ℚ)+1)/2 -(i+1) = ((N:ℚ)/2-i) - (1/2) by ring, map_sub]
  ring

/-- Iterate the deformed row-lowering identity, with the complete falling
factorial and the correct shift of the row index. -/
theorem falling_moment (R : ℕ → (S → S) → ℚ) (r : ℕ)
    (lower : ∀ N f, R (N+1) (fun x =>
        (PowerSeries.C (((N:ℚ)+1)/2)-x)^r*f (x+PowerSeries.C (1/2:ℚ))) =
      ((N:ℚ)+1)^r * R N f)
    {N j : ℕ} (hj : j ≤ N) :
    R N (fallingValue N j r) = (N.descFactorial j : ℚ)^r * R (N-j) (fun _ => 1) := by
  induction j generalizing N with
  | zero =>
    rw [show fallingValue N 0 r = (fun _ => 1) by funext x; simp [fallingValue]]
    simp
  | succ j ih =>
    obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [show fallingValue (N+1) (j+1) r = _ from funext (fallingValue_step N j r),
      lower, ih (by omega), Nat.succ_descFactorial_succ]
    simp [mul_pow, mul_assoc]

end

end BinomialPowerSums.DeformationBridge
