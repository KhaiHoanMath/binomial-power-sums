import BinomialPowerSums.SignedFreedomJumps
import BinomialPowerSums.SignedFreedomLogDigits

/-!
# First-prime action on the signed quadratic correction

At a fixed even distance from twice a prime the marked insertion
does not contribute. The remaining tangent is a multiple of the
logarithmic moment ratio. It is essential to keep the sign of the
even-index substitution in both the row and the low digit.
-/

namespace BinomialPowerSums.SignedFreedom.Digits

open PowerSeries Finset Filter Companions Coincident DigitTangent PrimeJet
  AperyConstants SignedHarmonicDigits
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 500000

variable {p s n : ℕ}

theorem oddH_even (r n : ℕ) : oddH r (2*n) = 0 := by
  let f (k : ℕ) := (-1:ℚ)^k * ((2*n).choose k:ℚ)^r *
    (r*((∑ i ∈ range k, reciprocalWeight i) - ∑ i ∈ range (2*n-k), reciprocalWeight i))
  have he := sum_range_reflect f (2*n+1)
  simp only [Nat.add_sub_cancel] at he
  have h : (∑ k ∈ range (2*n+1), f (2*n-k)) = - ∑ k ∈ range (2*n+1), f k := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range_succ_iff.mp hk
    have hs : (-1:ℚ)^(2*n-k) = (-1:ℚ)^k := by
      rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two k,
        show (2*n-k)%2=k%2 by omega]
    simp only [f,hs,Nat.choose_symm hk',Nat.sub_sub_self hk']
    ring
  rw [he] at h
  change ∑ k ∈ range (2*n+1), f k = 0
  linarith

private theorem even_product (s n : ℕ) (f g : ℚ⟦X⟧)
    (h : ∀ i,coeff (2*i) f = coeff (2*i) g) :
    coeff (2*n) (inverse s * f) = coeff (2*n) (inverse s * g) := by
  rw [coeff_mul,coeff_mul,inv_expansion]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  have he : a+b=2*n := mem_antidiagonal.mp hab
  obtain ⟨k,hk⟩ : ∃ k,a=2*k+1 ∨ b=2*k := by
    by_cases h : a%2=0
    · exact ⟨b/2,by omega⟩
    · exact ⟨a/2,by omega⟩
  rcases hk with rfl|rfl
  · simp only [coeff_evenExpansion_odd,zero_mul]
  · simp only [h]

private theorem odd_low_even (s n : ℕ) :
    coeff (2*n) (inverse s * mk (oddH (s+1))) = 0 := by
  rw [even_product s n _ 0 (by intro i; rw [coeff_mk,oddH_even,map_zero]),mul_zero,map_zero]

private theorem log_low_even (s n : ℕ) :
    coeff (2*n) (inverse s * mk (evenH (s+1))) =
      (-1:ℚ)^n * coeff n (logNormalized s) := by
  have he (i : ℕ) :
      coeff (2*i) (mk (evenH (s+1))) = coeff (2*i) (evenExpansion (logSeries s)) := by
    rw [coeff_mk,coeff_evenExpansion,logSeries,coeff_mk,←mul_assoc,←pow_add,
      show i+i=2*i by omega,pow_mul]
    norm_num
  rw [even_product s n _ _ he,inv_expansion,←map_mul,mul_comm (halfInverse _),logNormalized,coeff_evenExpansion]

private theorem refined_even (hp : p.Prime) (ho : 2 < p) (hs : 1 ≤ s) (hn : 2*n < p) :
    padicNorm p ((((p:ℚ)^2 * coeff (p*2+2*n) (full s) -
      (if n=0 then lead (s+1) else 0)) / p) -
      ((-1:ℚ)^n * coeff n (logNormalized s)) * (2*lead (s+1))) < 1 := by
  have h : p*2+2*n < p^2 := by nlinarith
  have hh := (full_approx hp ho hs).error _ h
  have hs0 : S (s+1) 0 = seed s := by ext k; rw [coeff_S_zero,coeff_seed]
  rw [map_sub,coeff_C_mul,map_sub,coeff_C_mul,map_add,first_block hp hn _ _ (Z_low _),
    first_block hp hn _ _ (euler_low _),first_block hp hn _ _ (mark_low _),
    coeff_euler,coeff_Z_two,pow_two (plain p _),plain,evenLow,oddLow,
    compact_product p s _ hn,compact_product p s _ hn,compact_product p s _ hn,
    hs0,inverse_seed,coeff_one,odd_low_even,log_low_even] at hh
  simp only [Nat.cast_ofNat,zero_mul,add_zero,mul_eq_zero,
    show (2:ℕ) ≠ 0 by decide,false_or] at hh
  split_ifs at hh ⊢ <;> simpa only [one_mul,zero_mul,div_eq_mul_inv,mul_comm] using hh

theorem corrected_residue (hp : p.Prime) (ho : 2 < p) (hs : 3 ≤ s) (hn : 2*n < p)
    (hu : padicNorm p (lead (s+1))⁻¹ ≤ 1) :
    padicNorm p ((((p:ℚ)^2 * coeff (p+n) (corrected s) +
      (if n=0 then 1 else 0)) / p) - (-2) * coeff n (logNormalized s)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := refined_even hp ho (by omega : 1 ≤ s) hn
  have hu' : padicNorm p (- ((lead (s+1))⁻¹ * (-1:ℚ)^n)) ≤ 1 := by
    rw [padicNorm.neg,padicNorm.mul]
    rcases neg_one_pow_eq_or ℚ n with he|he <;> simpa only [he,padicNorm.neg,padicNorm.one,mul_one]
  have he : (((p:ℚ)^2 * coeff (p+n) (corrected s) + (if n=0 then 1 else 0)) / p) -
      (-2) * coeff n (logNormalized s) =
      - ((lead (s+1))⁻¹ * (-1:ℚ)^n) *
      ((((p:ℚ)^2 * coeff (p*2+2*n) (full s) - (if n=0 then lead (s+1) else 0)) / p) -
        ((-1:ℚ)^n * coeff n (logNormalized s)) * (2*lead (s+1))) := by
    rw [scaled,pow_add,(hp.odd_of_ne_two ho.ne').neg_one_pow,
      show 2*(p+n) = p*2+2*n by omega]
    have hne := lead_ne (by omega : 4 ≤ s+1)
    have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    split_ifs with hz
    · subst n
      rw [pow_zero]
      field_simp
      ring
    · rcases neg_one_pow_eq_or ℚ n with hz|hz <;> rw [hz] <;> field_simp <;> ring
  rw [he,padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) hu').trans_lt h

theorem corrected_action (s : ℕ) (hs : 4 ≤ s) :
    FullPrimeBlocks.AtBlock 1 (corrected s - corrected 3)
      (C (-2:ℚ) * (logNormalized s - logNormalized 3)) := by
  intro n
  filter_upwards [eventually_gt_atTop (2*n+3),HarmonicDigits.rational_norm_le_one (lead (s+1))⁻¹,
    HarmonicDigits.rational_norm_le_one (lead (3+1))⁻¹] with p ho hu hv hp
  let : Fact p.Prime := ⟨hp⟩
  have h := padicNorm.sub.trans_lt (max_lt
    (corrected_residue hp (by omega) (by omega : 3 ≤ s) (by omega : 2*n < p) (hu hp))
    (corrected_residue hp (by omega) (by decide : 3 ≤ 3) (by omega : 2*n < p) (hv hp)))
  rw [sub_sub_sub_comm,←sub_div,add_sub_add_right_eq_sub,←mul_sub,←mul_sub,sq,mul_assoc,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)] at h
  simpa only [map_sub,coeff_C_mul,FullPrimeBlocks.m,FullPrimeBlocks.w,pow_one,one_mul] using h

end
end BinomialPowerSums.SignedFreedom.Digits
