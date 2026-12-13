import BinomialPowerSums.CertificateNegativeBlock
import BinomialPowerSums.NegativeRowVanishing

/-! # The first nonzero coefficient of the normalized numerator

We expand in the local variable `u = n+j` and swap variables, so that
the coefficient ring is now `ℚ[k]`. This allows application of the
sparse multiplicity argument to a polynomial representative of the
truncation.
-/

namespace BinomialPowerSums.RationalCertificate.Negative
open Polynomial Polynomial.Bivariate
noncomputable section

/-- Expand at the negative row and make the local variable outermost. -/
def atRow (j : ℕ) (W : ℚ[X][X]) : ℚ[X][X] :=
  swap (W.map (taylorEquiv (-(j:ℚ))).toRingEquiv.toRingHom)

/-- Evaluate coefficients of a polynomial in `k` at the negative row. -/
abbrev specialize (j : ℕ) := evalRingHom (-(j:ℚ))

private theorem coeff_swap (W : ℚ[X][X]) (d k : ℕ) :
    ((swap W).coeff d).coeff k = (W.coeff k).coeff d := by
  induction W using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, coeff_add, coeff_add]
  | monomial n a =>
    rw [swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul, coeff_X_pow, coeff_monomial]
    by_cases h : k = n
    · simp [h]
    · simp [h,Ne.symm h]

theorem atRow_coeff (j d k : ℕ) (W : ℚ[X][X]) :
    ((atRow j W).coeff d).coeff k = (taylor (-(j:ℚ)) (W.coeff k)).coeff d := by
  rw [atRow, coeff_swap, coeff_map]
  rfl

private theorem translate_u (j : ℕ) :
    taylor (-(j:ℚ)) (X + (j:ℚ[X])) = X := by
  change (taylorEquiv (-(j:ℚ))) (X + (j:ℚ[X])) = X
  rw [map_add, map_natCast, show (taylorEquiv (-(j:ℚ))) X = _ from taylor_X _]
  rw [map_neg, map_natCast, neg_add_cancel_right]

theorem atRow_extract (j d : ℕ) (V : ℚ[X][X]) :
    atRow j (C ((X + (j:ℚ[X])) ^ d) * V) = X^d * atRow j V := by
  rw [atRow, Polynomial.map_mul, Polynomial.map_C]
  change swap (C (taylor (-(j:ℚ)) ((X + (j:ℚ[X])) ^ d)) * _) = _
  rw [taylor_pow, translate_u, map_pow, map_mul, map_pow, swap_X]
  rfl

theorem atRow_constant (j : ℕ) (V : ℚ[X][X]) :
    (atRow j V).coeff 0 = V.map (specialize j) := by
  ext k
  rw [atRow_coeff, taylor_coeff_zero, coeff_map]
  rfl

theorem LocalNumerator.initial {r j M d : ℕ} {A W V : ℚ[X][X]}
    (hW : LocalNumerator r j M A W) (hd : W = C ((X + (j:ℚ[X])) ^ d) * V) :
    X ^ ((r-d)/2) ∣ V.map (specialize j) := by
  have hshift := congrArg (atRow j) hd
  rw [atRow_extract] at hshift
  have he : atRow j ((X - C (X + (j:ℚ[X])))^r * W) = (C X-X)^r * atRow j W := by
    unfold atRow
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    change swap ((X - C (taylor (-(j:ℚ)) (X + (j:ℚ[X]))))^r * _) = _
    rw [translate_u, map_mul, map_pow, map_sub, swap_Y, swap_X]
  have hs := NegativeRow.initial_coefficient (r:=r) (d:=d) (atRow j W)
    (by rw [hshift]; exact dvd_mul_right ..)
  have hr (i : ℕ) (hi : i < r) : X^r ∣ ((C X-X)^r * atRow j W).coeff i := by
    rw [← he, X_pow_dvd_iff]
    intro k hk
    obtain ⟨z,hz⟩ := hW.origin k hk
    rw [atRow_coeff, hz, taylor_mul, taylor_pow, translate_u]
    exact X_pow_dvd_iff.mp (dvd_mul_right ..) i hi
  have hh : (atRow j W).coeff d = V.map (specialize j) := by
    rw [hshift, ← atRow_constant]
    simpa only [zero_add] using coeff_X_pow_mul (atRow j V) d 0
  rw [← hh]
  exact hs hr

theorem specialize_zero {j : ℕ} {V : ℚ[X][X]} (h : V.map (specialize j) = 0) :
    C (X + (j:ℚ[X])) ∣ V := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have hi := congrArg (fun p : ℚ[X] => p.coeff i) h
  rw [coeff_map, coeff_zero] at hi
  have hd : X - C (-(j:ℚ)) ∣ V.coeff i := dvd_iff_isRoot.mpr hi
  simpa only [map_neg, map_natCast, sub_neg_eq_add] using hd

end
end BinomialPowerSums.RationalCertificate.Negative
