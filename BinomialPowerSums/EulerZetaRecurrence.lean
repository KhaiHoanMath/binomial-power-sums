import BinomialPowerSums.AperyConstants
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.PowerSeries.Exp

/-! # Even zeta values in the logarithmic derivative of the sine product

After rescaling the Bernoulli generating series by `2i`, its product with
`sin X / X` is `exp(-iX)`. This identifies every coefficient of
`1 − X cot X` with the corresponding even zeta value.
-/

namespace BinomialPowerSums.AperyConstants

open PowerSeries Complex
open scoped PowerSeries

noncomputable section

def zetaWeight (i : ℕ) : ℝ :=
  if Even (i+1) then 2 * ∑' k : ℕ, 1 / (k:ℝ)^(i+1) else 0

private abbrev ιQ := Rat.castHom ℂ
private abbrev S := PowerSeries.map ιQ sinc
private abbrev K := PowerSeries.map ιQ cosine
private abbrev E (u : ℂ) := rescale u (PowerSeries.exp ℂ)
private abbrev B := rescale (2*I) (bernoulliPowerSeries ℂ)

private theorem exp_phase (u : ℂ) (hu : u^2 = -1) :
    E u = K + C u * (X * S) := by
  ext n
  cases n with
  | zero =>
    have hK : coeff 0 K = 1 := by simp [K, coeff_map, cosine]
    have hS : coeff 0 (X*S) = 0 := by rw [mul_comm]; exact coeff_zero_mul_X _
    rw [map_add, hK, coeff_C_mul, hS, mul_zero, add_zero]
    simp [E, coeff_rescale]
  | succ n =>
    simp only [E, K, S, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_map, coeff_rescale,
      coeff_exp, cosine, sinc, coeff_mk]
    rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · have he : n = 2*k := by omega
      rw [he]
      have hpow : u^(2*k+1) = (-1:ℂ)^k*u := by rw [pow_succ, pow_mul, hu]
      simp only [show (2*k+1)%2 ≠ 0 by omega, show (2*k)%2 = 0 by omega, if_false, if_true,
        show (2*k)/2 = k by omega, map_zero, zero_add, hpow]
      simp [ιQ, eq_ratCast]
      ring
    · have he : n = 2*k+1 := by omega
      rw [he]
      have hpow : u^(2*k+1+1) = (-1 : ℂ)^(k+1) := by
        rw [show 2*k+1+1 = 2*(k+1) by omega, pow_mul, hu]
      simp only [show (2*k+1+1)%2 = 0 by omega, show (2*k+1)%2 ≠ 0 by omega, if_false,
        if_true, show (2*k+1+1)/2 = k+1 by omega, map_zero, mul_zero, add_zero, hpow]
      simp [ιQ, eq_ratCast]
      ring

private theorem bernoulli_mul_sinc : B*S = E (-I) := by
  have hp := exp_phase I I_sq
  have hm := exp_phase (-I) (by simp)
  have H : B * (E I * E I - 1) = C (2*I)*X := by
    have h := congrArg (rescale (2*I)) (bernoulliPowerSeries_mul_exp_sub_one ℂ)
    rw [map_mul, map_sub, map_one, rescale_X] at h
    simpa only [E, exp_mul_exp_eq_exp_add, ← two_mul] using h
  have hU : E I * E (-I) = 1 := by
    simp [E, exp_mul_exp_eq_exp_add]
  have hD : E I - E (-I) = C (2*I)*X * S := by rw [hp,hm, map_neg, map_mul, map_ofNat]; ring
  have hM : B * (E I - E (-I)) = C (2*I)*X * E (-I) := calc
    _ = B * (E I * E I - 1) * E (-I) := by
      linear_combination -B * E I * hU
    _ = _ := by rw [H]
  rw [hD] at hM
  have hn : C ((2:ℂ)*I) ≠ 0 := by simpa only [map_zero] using (C_injective.ne (show (2:ℂ)*I ≠ 0 by norm_num))
  apply mul_left_cancel₀ (mul_ne_zero hn X_ne_zero)
  linear_combination hM

private theorem log_sinc_series :
    PowerSeries.map ιQ (1 - cosine*sinc⁻¹) = 1 - B - C I*X := by
  have hcancel : S * PowerSeries.map ιQ sinc⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel _ (by simp), map_one]
  have hB : (B + C I *X)*S = K := by
    rw [add_mul, bernoulli_mul_sinc, exp_phase (-I) (by simp), map_neg]
    ring
  rw [map_sub, map_one, map_mul]
  change 1 - K * _ = _
  rw [← hB, mul_assoc, hcancel, mul_one]
  ring

/-- The shifted Euler weights of the companion logarithmic recurrence. -/
theorem coeff_cot_zeta (i : ℕ) :
    Real.pi^(i+1) * ((coeff (i+1) (1 - cosine*sinc⁻¹) : ℚ) : ℝ) = zetaWeight i := by
  let t := coeff (i+1) (1 - cosine*sinc⁻¹ : PowerSeries ℚ)
  have h : (t:ℂ) = -((2*I)^(i+1) * ((bernoulli (i+1) : ℚ):ℂ) / (i+1).factorial) -
      I * (if i+1=1 then 1 else 0) := calc
    _ = coeff (i+1) (PowerSeries.map ιQ (1 - cosine*sinc⁻¹)) := by rw [coeff_map]; rfl
    _ = _ := by
      rw [log_sinc_series]
      simp only [map_sub, coeff_one, Nat.succ_ne_zero, if_false, zero_sub, B, coeff_rescale,
        bernoulliPowerSeries, coeff_mk, coeff_C_mul, coeff_X, eq_ratCast, Rat.cast_div, Rat.cast_natCast]
      ring
  change Real.pi^(i+1) * (t:ℝ) = _
  apply Complex.ofReal_injective
  by_cases he : Even (i+1)
  · obtain ⟨k,hk⟩ := he
    have hk' : i+1 = 2*k := by omega
    have hk0 : k ≠ 0 := by omega
    have e : Even (i+1) := ⟨k,hk⟩
    rw [zetaWeight, if_pos e, hk', (hasSum_zeta_nat hk0).tsum_eq]
    simp only [hk', show 2*k ≠ 1 by omega, if_false, mul_zero, sub_zero, mul_pow, pow_mul I, I_sq] at h
    push_cast
    rw [h]
    have hpow : (2:ℂ)^(2*k) = 2^(2*k-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow, pow_succ]
    ring
  · rw [zetaWeight, if_neg he]
    push_cast
    by_cases h₁ : i = 0
    · subst i
      norm_num [bernoulli_one] at h
      rw [h]
      ring
    · have hz := bernoulli_eq_zero_of_odd (Nat.not_even_iff_odd.mp he) (by omega : 1 < i+1)
      simp [hz, h₁] at h
      simp [h]

end
end BinomialPowerSums.AperyConstants
