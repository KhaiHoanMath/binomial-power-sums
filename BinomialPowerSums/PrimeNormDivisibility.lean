import BinomialPowerSums.TaylorTracking

/-! # Polynomial divisibility from uniform prime-adic bounds -/

namespace BinomialPowerSums.OrdinaryDigitExpansion

open Filter Polynomial ArithmeticTransfer

/-- A polynomial whose values at all large primes vanish to prime-adic order
at least w has a zero at the origin of multiplicity at least w. -/
theorem X_pow_dvd_of_prime_norm (Q : ℚ[X]) (w : ℕ)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → padicNorm p (Q.eval (p:ℚ)) ≤ ((p:ℚ)⁻¹)^w) :
    X^w ∣ Q := by
  apply X_pow_dvd_iff.mpr
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hzero (i : ℕ) (hi : i<k) : PowerSeries.coeff i (Q:PowerSeries ℚ)=0 := by
      simpa only [Polynomial.coeff_coe] using ih i hi (by omega)
    have ht := tracks_of_taylor_vanishing Q 1 (Q:PowerSeries ℚ) (fun p:ℕ => Q.eval (p:ℚ)) k
      (by simp) (by simp) (by simp) hzero
    have hn : Tracks (fun p:ℕ => -(Q.eval (p:ℚ)/(p:ℚ)^k)) 0 := by
      filter_upwards [h] with p hv hp
      let : Fact p.Prime := ⟨hp⟩
      have hpq : 1 < (p:ℚ) := by exact_mod_cast hp.one_lt
      have hi : (p:ℚ)⁻¹<1 := (inv_lt_one₀ (by positivity)).mpr hpq
      have hp0 : 0<(p:ℚ)⁻¹ := by positivity
      have hpow (u : ℕ) : padicNorm p ((p:ℚ)^u)=((p:ℚ)⁻¹)^u := by
        induction u with
        | zero => simp
        | succ u ih' => rw [pow_succ,padicNorm.mul,ih',padicNorm.padicNorm_p_of_prime,pow_succ]
      rw [sub_zero,padicNorm.neg,padicNorm.div,hpow,div_lt_one (pow_pos hp0 k)]
      exact (hv hp).trans_lt (pow_lt_pow_right_of_lt_one₀ hp0 hi hk)
    have hz := (ht.add hn).zero_of_eventually_zero (by simp)
    simpa only [add_zero,Polynomial.coeff_coe] using hz

/-- A prime-adic bound sampled along an affine progression detects
multiplicity at the constant point of the progression. -/
theorem linear_pow_dvd_of_prime_norm (P : ℚ[X]) (w : ℕ) (a b : ℚ) (ha : a ≠ 0)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → padicNorm p (P.eval (a*(p:ℚ)+b)) ≤ ((p:ℚ)⁻¹)^w) :
    (X-C b)^w ∣ P := by
  obtain ⟨G,hG⟩ := X_pow_dvd_of_prime_norm (P.comp (C a*X + C b)) w (by simpa using h)
  have he := congrArg (fun T : ℚ[X] => T.comp (C a⁻¹*(X-C b))) hG
  have hc : (C a*X + C b).comp (C a⁻¹*(X-C b)) = X := by
    simp only [add_comp,mul_comp,X_comp,C_comp,←mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
    abel
  rw [Polynomial.comp_assoc,hc,comp_X,mul_comp,pow_comp,X_comp,mul_pow] at he
  refine ⟨C a⁻¹ ^ w * G.comp (C a⁻¹*(X-C b)), ?_⟩
  rw [he]
  ring

end BinomialPowerSums.OrdinaryDigitExpansion
