import BinomialPowerSums.SignedFreedomJumps

/-!
# Uniform denominator bounds for the corrected differences

The corrected full expression has weight two. Dividing out the
squared seed leaves only the high digit in this leading weight.
Consequently the extra denominator disappears at every nonmultiple
of the prime. At the prime itself it cancels between exponents.
-/

namespace BinomialPowerSums.SignedFreedom.Digits

open PowerSeries Filter Coincident DigitTangent SignedHarmonicDigits
open scoped PowerSeries
noncomputable section

variable {p s : ℕ}

/-- The normalized quadratic correction reproduces its high digit
throughout the two-digit window in the original row variable. -/
theorem full_lucas (hp : p.Prime) (ho : 2 < p) (hs : 1 ≤ s) :
    Small p (C ((p:ℚ)^2) * full s - expand p hp.ne_zero (full s)) := by
  have hr : 2 ≤ s+1 := by omega
  have h := signed_approx hp ho hr 0
  have hb := expanded hp (full s) (fun _ hi ↦ integral_before hp ho hs (by omega))
  have h₀ := ((h.mul hp h).first hp).mul hp hb
  have h₁ := (corrected_approx hp ho hr).first hp
  have hs₀ : S (s+1) 0 = seed s := by ext n; rw [coeff_S_zero,coeff_seed]
  have he : seed s ^ 2 * full s = Z (s+1) := by
    rw [full,← mul_assoc,← mul_pow,seed_inverse,one_pow,one_mul]
  have hi : Bounded p (inverse s) := fun n _ ↦ inverse_integral _ _ _ hp
  have hi₂ : Bounded p (inverse s ^ 2) := by rw [sq]; exact hi.mul hp hi
  have hse : inverse s ^ 2 * seed s ^ 2 = 1 := by rw [← mul_pow,inverse_seed,one_pow]
  simp only [pow_zero,map_one,one_mul,hs₀] at h₀
  rw [← he,map_mul,map_pow (expand p hp.ne_zero)] at h₁
  convert hi₂.mul_small hp (h₁.sub hp h₀) using 1
  linear_combination (expand p hp.ne_zero (full s) - C ((p:ℚ)^2) * full s) * hse

private theorem upper_bound (hp : p.Prime) (ho : 4 < p) (hs : 3 ≤ s)
    (hu : padicNorm p (lead (s+1))⁻¹ ≤ 1) {n : ℕ} (hn : p < n) (hn' : n < 2*p) :
    padicNorm p ((p:ℚ) * coeff n (corrected s)) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hnd : ¬p ∣ 2*n := by
    intro h
    obtain ⟨k,hk⟩ := (hp.odd_of_ne_two (by omega)).coprime_two_right.dvd_of_dvd_mul_left h
    rcases lt_or_ge k 2 with hk'|hk'
    · have := Nat.mul_le_mul_left p (show k ≤ 1 by omega)
      omega
    · have := Nat.mul_le_mul_left p hk'
      omega
  have hh := full_lucas hp (by omega) (show 1 ≤ s by omega) (2*n) (by nlinarith)
  rw [map_sub,coeff_C_mul,coeff_expand_of_not_dvd _ _ _ hnd,sub_zero,sq,mul_assoc] at hh
  have hz := HarmonicDigits.den_zero_of_scaled_small hp _ hh
  have hi : padicNorm p ((p:ℚ)*coeff (2*n) (full s)) ≤ 1 := by
    rw [←Rat.num_div_den ((p:ℚ)*coeff (2*n) (full s)),padicNorm.div,
      (padicNorm.nat_eq_one_iff _).mpr (fun hd ↦
        (hp.factorization_pos_of_dvd (Rat.den_nz _) hd).ne' hz),div_one]
    exact padicNorm.of_int _
  have hu' : padicNorm p ((-1:ℚ)^n) = 1 := by
    rcases neg_one_pow_eq_or ℚ n with he|he <;> rw [he] <;> simp
  rw [scaled,mul_left_comm,mul_left_comm (p:ℚ),padicNorm.mul,padicNorm.mul,hu',one_mul]
  exact mul_le_one₀ hu (padicNorm.nonneg _) hi

theorem corrected_safe {s : ℕ} (hs : 4 ≤ s) :
    FullPrimeBlocks.Safe (corrected s - corrected 3) := by
  have hs' : 3 ≤ s := by omega
  filter_upwards [initial_integral hs',initial_integral (le_refl 3),eventually_gt_atTop 4,
    HarmonicDigits.rational_norm_le_one (lead (s+1))⁻¹,HarmonicDigits.rational_norm_le_one (lead (3+1))⁻¹]
    with p h₁ h₂ ho hu hv hp
  let : Fact p.Prime := ⟨hp⟩
  have h (n : ℕ) (hn : n < p) : padicNorm p (coeff n (corrected s - corrected 3)) ≤ 1 := by
    rw [map_sub]
    exact padicNorm.sub.trans (max_le (h₁ hp n hn) (h₂ hp n hn))
  refine ⟨h,?_⟩
  intro n hn
  change n < 2*p at hn
  change padicNorm p ((p:ℚ)*coeff n (corrected s - corrected 3)) ≤ 1
  rcases lt_trichotomy n p with hl|rfl|hl
  · rw [padicNorm.mul]
    exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _) (h n hl)
  · have hh := padicNorm.sub.trans_lt (max_lt (corrected_lower hp (by omega) hs' (hu hp))
      (corrected_lower hp (by omega) (le_refl 3) (hv hp)))
    rw [←sub_div,add_sub_add_right_eq_sub,←mul_sub,sq,mul_assoc,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)] at hh
    rw [map_sub]
    exact hh.le
  · rw [map_sub,mul_sub]
    exact padicNorm.sub.trans (max_le (upper_bound hp ho hs' (hu hp) hl hn)
      (upper_bound hp ho (le_refl 3) (hv hp) hl hn))

end
end BinomialPowerSums.SignedFreedom.Digits
