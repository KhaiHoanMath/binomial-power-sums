import BinomialPowerSums.ArithmeticTransfer
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-! # Extraction of Taylor coefficients at varying primes -/

namespace BinomialPowerSums.OrdinaryDigitExpansion

open Filter ArithmeticTransfer Polynomial
noncomputable section

theorem tracks_polynomial (P : ℚ[X]) : Tracks (fun p ↦ P.eval (p:ℚ)) (P.eval 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using hP.add hQ
  | monomial i a =>
    simpa [Polynomial.eval_monomial] using (Tracks.const a).mul (Tracks.prime.pow i)

private theorem inverse_tracks_one {w : ℕ → ℚ} (h : Tracks w 1) :
    Tracks (fun p ↦ (w p)⁻¹) 1 := by
  filter_upwards [h] with p hp hprime
  let : Fact p.Prime := ⟨hprime⟩
  have hx := hp hprime
  have hnorm : padicNorm p (w p) = 1 := by
    have he := padicNorm.add_eq_max_of_ne
      (show padicNorm p (w p-1) ≠ padicNorm p 1 by simpa using hx.ne)
    simpa [max_eq_right hx.le] using he
  have hn : w p ≠ 0 := fun hz ↦ by simp [hz] at hnorm
  rw [show (w p)⁻¹-1 = -(w p-1)/(w p) by field_simp; ring,
    padicNorm.div,padicNorm.neg,hnorm,div_one]
  exact hx

/-- If a rational expression has a unit constant denominator, evaluation at
p and division by p^d detects its first nonzero Taylor coefficient modulo p. -/
theorem tracks_of_taylor_vanishing (P Q : ℚ[X]) (F : PowerSeries ℚ) (v : ℕ → ℚ) (d : ℕ)
    (hQ : Q.eval 0=1) (hF : F*(Q:PowerSeries ℚ)=(P:PowerSeries ℚ))
    (hv : ∀ᶠ p in atTop, p.Prime → v p * Q.eval (p:ℚ)=P.eval (p:ℚ))
    (hzero : ∀ j < d, PowerSeries.coeff j F=0) :
    Tracks (fun p ↦ v p/(p:ℚ)^d) (PowerSeries.coeff d F) := by
  obtain ⟨G,hG⟩ := PowerSeries.X_pow_dvd_iff.mpr hzero
  have hdiv : (PowerSeries.X : PowerSeries ℚ)^d ∣ (P:PowerSeries ℚ) := by
    exact ⟨G*(Q:PowerSeries ℚ),by rw [← hF,hG,mul_assoc]⟩
  obtain ⟨T,hT⟩ := Polynomial.X_pow_dvd_iff.mpr
    (show ∀ j<d, P.coeff j=0 from fun j hj ↦ by simpa only [Polynomial.coeff_coe] using (PowerSeries.X_pow_dvd_iff.mp hdiv) j hj)
  have hGQ : G*(Q:PowerSeries ℚ)=(T:PowerSeries ℚ) := by
    apply mul_left_cancel₀ (pow_ne_zero d (PowerSeries.X_ne_zero (R:=ℚ)))
    rw [← mul_assoc,← hG,hF,hT]
    simp
  have he : T.eval 0 = PowerSeries.coeff d F := by
    have h := congrArg PowerSeries.constantCoeff hGQ
    rw [hG,PowerSeries.coeff_X_pow_mul'] 
    simpa [← Polynomial.coeff_zero_eq_eval_zero,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.constantCoeff_coe,Polynomial.coeff_zero_eq_eval_zero,hQ] using h.symm
  have hw : Tracks (fun p ↦ Q.eval (p:ℚ)) 1 := by simpa [hQ] using tracks_polynomial Q
  have htrack := (tracks_polynomial T).mul (inverse_tracks_one hw)
  rw [← he]
  filter_upwards [htrack,hv,hw] with p h₁ h₂ h₃ hp
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq : Q.eval (p:ℚ) ≠ 0 := by
    intro hz
    have hh := h₃ hp
    simp [hz] at hh
  have ho := h₂ hp
  rw [hT,eval_mul,eval_pow,eval_X] at ho
  have hx : v p/(p:ℚ)^d=T.eval (p:ℚ)*(Q.eval (p:ℚ))⁻¹ := by
    field_simp
    linear_combination ho
  simpa [hx] using h₁ hp

end
end BinomialPowerSums.OrdinaryDigitExpansion
