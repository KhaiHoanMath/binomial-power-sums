import BinomialPowerSums.OrdinarySecondDigitQuotient

/-!
# The common tangent of normalized ordinary companions

The first correction of a row is the truncated harmonic series times
the expanded Euler derivative. Subtracting the seed correction before
dividing cancels the contribution of the seed derivative.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open PowerSeries Finset HarmonicDigits Companions AperyConstants
open scoped PowerSeries
noncomputable section

variable {p r d : ℕ}

private theorem mul_expand_initial (p : ℕ) (hp : p ≠ 0) (f g : ℚ⟦X⟧)
    {b : ℕ} (hb : b < p) :
    coeff b (f * expand p hp g) = coeff b f * coeff 0 g := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single_of_mem (b,0) (HasAntidiagonal.mem_antidiagonal.mpr (by simp))]
  · simp only [coeff_expand, dvd_zero, if_true,Nat.zero_div]
  rintro ⟨i,j⟩ hij hne
  have h : i+j=b := HasAntidiagonal.mem_antidiagonal.mp hij
  have hj : j ≠ 0 := by
    intro e
    apply hne
    exact Prod.ext (by dsimp; omega) e
  have hnd : ¬p ∣ j := by
    intro hdiv
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hdiv
    omega
  rw [coeff_expand_of_not_dvd _ _ _ hnd,mul_zero]

theorem coeff_multiplier (r p : ℕ) (hp : p ≠ 0) {b : ℕ} (hb : b < p) :
    coeff b (multiplier r p hp) = coeff b (normalized r) := by
  rw [multiplier,← mul_assoc,mul_expand_initial _ _ _ _ hb,coeff_seed,ordinary_zero,
    Nat.cast_one,mul_one, normalized,mul_comm (HarmonicDigits.harmonic r), coeff_mul, coeff_mul]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  have he : i+j=b := HasAntidiagonal.mem_antidiagonal.mp hij
  rw [low,Polynomial.coeff_coe,coeff_trunc,if_pos (by omega : j < p)]

private theorem raw_small (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) (d : ℕ) :
    Small p (C (p:ℚ)⁻¹ * (C ((p:ℚ)^d)*raw r d - low p (seed r)*expand p hp.ne_zero (raw r d)) -
      low p (HarmonicDigits.harmonic r)*expand p hp.ne_zero (euler (raw r d))) := by
  intro n hn
  have ha : n/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [sq] using hn)
  have hb := Nat.mod_lt n hp.pos
  have hh := ordinary_second_digit_coeff p (n/p) (n%p) r d hp ho ha hb hr
  rw [Nat.div_add_mod] at hh
  simp only [map_sub, coeff_C_mul, low, coeff_trunc_expand, coeff_euler,
    coeff_harmonic,coeff_seed,raw,coeff_mk]
  apply lt_of_eq_of_lt _ hh
  congr 1
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp
  ring

theorem quotient_approx (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) (d : ℕ) :
    Approx p (C ((p:ℚ)^d)*quotient r d)
      (expand p hp.ne_zero (quotient r d))
      (multiplier r p hp.ne_zero * expand p hp.ne_zero (euler (quotient r d))) := by
  have hb := expanded hp (quotient r d) (fun _ hn ↦ quotient_before hp r d hn)
  have ht := expanded_euler hp (quotient r d) (fun _ hn ↦ quotient_before hp r d hn)
  refine ⟨hb,(bounded_multiplier r hp).mul hp ht,?_⟩
  have hs := raw_small hp ho hr 0
  rw [pow_zero,map_one,one_mul,raw_zero] at hs
  have hi : Bounded p (HarmonicDigits.inverse r) := fun n _ ↦ inverse_integral _ _ _ hp
  have h := hi.mul_small hp ((raw_small hp ho hr d).sub hp (hs.mul hp hb))
  rw [← seed_quotient r d,euler_mul,map_add,map_mul,map_mul,map_mul] at h
  convert h using 1
  unfold multiplier
  linear_combination (C (p:ℚ)⁻¹ * (expand p hp.ne_zero (quotient r d) -
    C ((p:ℚ)^d)*quotient r d)) * inverse_seed r

theorem quotient_digit (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) (d n : ℕ) (hn : n < p^2) :
    padicNorm p ((p:ℚ)^d * coeff n (quotient r d) -
      if p ∣ n then coeff (n/p) (quotient r d) else 0) < 1 := by
  have h := (quotient_approx hp ho hr d).first hp n hn
  rwa [map_sub,coeff_C_mul,coeff_expand] at h

end
end BinomialPowerSums.Coincident.DigitTangent
