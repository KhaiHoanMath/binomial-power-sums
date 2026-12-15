import BinomialPowerSums.CompleteMixedHarmonicLaw
import BinomialPowerSums.OrdinarySecondDigitDirections

/-!
# A weight-one invariant of the first ordinary companion

The logarithmic derivative of the seed solution provides a
normalization that cancels the differentiated low-digit multiplier.
The slope of the first normalized companion in this logarithmic
coordinate satisfies the same prime-digit law as the harmonic ratio.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open PowerSeries Finset HarmonicDigits AperyConstants
open scoped PowerSeries
noncomputable section

variable {p r : ℕ} {f g ell : ℚ⟦X⟧}

private theorem euler_expand (p : ℕ) (hp : p ≠ 0) (x : ℚ⟦X⟧) :
    euler (expand p hp x) = C (p:ℚ) * expand p hp (euler x) := by
  ext n
  rw [coeff_euler,coeff_C_mul]
  by_cases h : p ∣ n
  · obtain ⟨k,rfl⟩ := h
    rw [coeff_expand_mul,coeff_expand_mul,coeff_euler,Nat.cast_mul,mul_assoc]
  · rw [coeff_expand_of_not_dvd _ _ _ h,coeff_expand_of_not_dvd _ _ _ h,
      mul_zero,mul_zero]

private theorem euler_small (hp : p.Prime) (hf : Small p f) : Small p (euler f) := by
  let : Fact p.Prime := ⟨hp⟩
  intro n hn
  rw [coeff_euler,padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)).trans_lt (hf n hn)

private theorem euler_scale (x : ℚ⟦X⟧) (c : ℚ) : euler (C c * x) = C c * euler x := by
  rw [euler_mul,show euler (C c) = 0 by simp [euler],zero_mul,zero_add]

private theorem differentiated (hp : p.Prime) (c : ℚ)
    (h : Approx p (C ((p:ℚ)*c) * f) (expand p hp.ne_zero f)
      (ell * expand p hp.ne_zero g))
    (hl : Bounded p ell) (hg : Bounded p (expand p hp.ne_zero (euler g))) :
    Small p (C c * euler f - expand p hp.ne_zero (euler f) -
      euler ell * expand p hp.ne_zero g) := by
  have hs : Small p (C (p:ℚ)) := by
    intro n _
    rw [coeff_C]
    split_ifs
    · exact padicNorm.padicNorm_p_lt_one hp.one_lt
    · simp
  have ht := euler_small hp h.error
  have sub (x y : ℚ⟦X⟧) : euler (x-y) = euler x - euler y := by
    simp [euler,mul_sub]
  rw [sub,euler_scale,sub,euler_scale,euler_expand,euler_mul,euler_expand,
    map_mul] at ht
  have he : C (p:ℚ)⁻¹ * C (p:ℚ) = 1 := by
    rw [← map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℚ) ≠ 0),map_one]
  have h' := ht.add hp (hs.mul hp (hl.mul hp hg))
  convert h' using 1
  linear_combination (expand p hp.ne_zero (euler f) - C c * euler f) * he

theorem logSpeed_constant (r : ℕ) : constantCoeff (logSpeed r) = 1 := by
  simp [logSpeed,euler]

theorem logSpeed_digit (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) :
    Small p (logSpeed r - (1 + euler (multiplier r p hp.ne_zero)) *
      expand p hp.ne_zero (logSpeed r)) := by
  have h := harmonic_approx hp ho hr
  have hb : Bounded p (expand p hp.ne_zero (euler (logSpeed r))) := by
    let : Fact p.Prime := ⟨hp⟩
    apply expanded_euler hp
    intro i hi
    rw [logSpeed,map_add,coeff_euler]
    apply padicNorm.nonarchimedean.trans (max_le _ _)
    · exact Bounded.one p _ (by nlinarith [hp.pos])
    · rw [padicNorm.mul]
      exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _) (normalized_before _ _ _ hp hi)

  have hd := differentiated (f:=normalized r) (g:=logSpeed r) hp 1 (by rw [mul_one]; exact h)
    (bounded_multiplier r hp) hb
  convert hd using 1
  rw [map_one,one_mul,add_mul,one_mul,logSpeed,map_add,map_one]
  ring

theorem companion_digit (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) :
    Small p (C (p:ℚ) * euler (ratio r 1) - (1 + euler (multiplier r p hp.ne_zero)) *
      expand p hp.ne_zero (euler (ratio r 1))) := by
  have h := quotient_approx hp ho hr 2
  have he : Approx p (C ((p:ℚ)*p) * ratio r 1) (expand p hp.ne_zero (ratio r 1))
      (multiplier r p hp.ne_zero * expand p hp.ne_zero (euler (ratio r 1))) := by
    rw [←sq]
    exact h
  rw [add_mul,one_mul,← sub_sub]
  apply differentiated hp _ he (bounded_multiplier r hp)
  let : Fact p.Prime := ⟨hp⟩
  apply expanded_euler hp
  intro i hi
  rw [coeff_euler,padicNorm.mul]
  exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _) (quotient_before hp r 2 hi)

end
end BinomialPowerSums.Coincident.DigitTangent
