import BinomialPowerSums.PrimePowers
import Mathlib.Tactic

/-! # The nonzero coefficient in the second alternating congruence -/

namespace BinomialPowerSums.Companions

open PowerSeries

noncomputable section

/-- The coefficient `e_{s+1,j}` in the braces of the congruence modulo `p²`. -/
def halfPrimeCoefficient (s j : ℕ) : ℤ :=
  if j=0 then 2 else
    2 * (((s+2*j).choose s : ℤ) - 2*((s+2*j-1).choose s : ℤ))

theorem coeff_halfPrime_series {R : Type*} [CommRing R] (D : R) (s j : ℕ) :
    coeff (2*j) (geometric (-D)^(s+1) * (1+2*C D*X) +
      geometric D^(s+1) * (1-2*C D*X)) =
    D^(2*j) * ((halfPrimeCoefficient s j : ℤ) : R) := by
  have h (u v : PowerSeries R) :
      u * (1+2*C D*X) + v * (1-2*C D*X) =
      (u+v) + ((u-v)*C (2*D))*X := by simp only [map_mul, map_ofNat]; ring
  rw [h]
  cases j with
  | zero =>
    simp [halfPrimeCoefficient, coeff_zero_eq_constantCoeff, ← coeff_zero_eq_constantCoeff_apply
      (geometric D), ← coeff_zero_eq_constantCoeff_apply (geometric (-D))]
    ring
  | succ j =>
    let d := 2*j+1
    have hdeg : 2*(j+1) = d+1 := by dsimp [d]; omega
    have hodd : Odd d := ⟨j, rfl⟩
    have heven : Even (d+1) := ⟨j+1, by dsimp [d]; omega⟩
    have hsub : s+(d+1)-1 = s+d := by omega
    simp only [halfPrimeCoefficient, Nat.succ_ne_zero, if_false, hdeg, hsub, map_add,
      coeff_succ_mul_X, coeff_mul_C, map_sub, coeff_geometric_pow, hodd.neg_pow,
      heven.neg_pow, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]
    rw [pow_succ]
    ring

theorem halfPrimeCoefficient_pos (s j : ℕ) (h : 2*j < s) :
    0 < halfPrimeCoefficient s j := by
  by_cases hj : j=0
  · simp [halfPrimeCoefficient, hj]
  let d := 2*j
  have hd : 0 < d := by dsimp [d]; omega
  let B := (s+d-1).choose s
  let A := (s+d).choose s
  have hB : 0 < B := Nat.choose_pos (by omega)
  have hstep : B * (s+d) = A*d := by
    have he := Nat.choose_mul_succ_eq (s+d-1) s
    simpa only [show s+d-1+1 = s+d by omega, Nat.add_sub_cancel_left] using he
  have hlt : 2*B*d < A*d := by
    rw [← hstep, show 2*B*d = B*(d+d) by ring]
    exact Nat.mul_lt_mul_of_pos_left (by dsimp [d]; omega) hB
  have hBA : 2*B < A := Nat.lt_of_mul_lt_mul_right hlt
  have hBA' : 2 * (B : ℤ) < A := by exact_mod_cast hBA
  change 0 < (if j=0 then 2 else 2*((A : ℤ) - 2*(B : ℤ)))
  rw [if_neg hj]
  omega

end
end BinomialPowerSums.Companions
