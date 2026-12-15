import BinomialPowerSums.SignedFreedomLogRaw
import BinomialPowerSums.OrdinarySecondDigitQuotient

/-!
# Lucas law for the logarithmically weighted signed series

Work first on the original row index. Discarding the odd rows
preserves the digit law because odd low digits kill the signed seed.
Dividing by the seed and undoing the even-index substitution yields
a full-prime law without a residue sign.
-/

namespace BinomialPowerSums.SignedFreedom.Digits

open Finset PowerSeries Companions LucasRelations Coincident Coincident.SignedHarmonicDigits
open Coincident.DigitTangent
open scoped PowerSeries
noncomputable section

private def evenExpansion : ℚ⟦X⟧ →+* ℚ⟦X⟧ :=
  (expand 2 (by decide)).toRingHom.comp (rescale (-1))

private theorem coeff_evenExpansion (f : ℚ⟦X⟧) (n : ℕ) :
    coeff (2*n) (evenExpansion f) = (-1:ℚ)^n*coeff n f := by
  simp only [evenExpansion,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe,coeff_expand_mul,coeff_rescale]

private theorem coeff_evenExpansion_odd (f : ℚ⟦X⟧) (n : ℕ) :
    coeff (2*n+1) (evenExpansion f) = 0 := by
  change coeff (2*n+1) (expand 2 (by decide) (rescale (-1) f)) = 0
  apply coeff_expand_of_not_dvd
  intro h
  obtain ⟨k,hk⟩ := h
  omega

private theorem seed_expansion (s : ℕ) : seed s = evenExpansion (HalfBlocks.F s) := by
  ext n
  obtain ⟨k,hk | hk⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  · subst n
    rw [coeff_seed,coeff_evenExpansion]
    simp only [HalfBlocks.F,coeff_mk,alternating,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one,← mul_assoc,← pow_add,show k+k=2*k by omega,pow_mul]
    norm_num
    simp [signedRow]
  · subst n
    rw [coeff_seed,signed_odd,Int.cast_zero,coeff_evenExpansion_odd]

private theorem expansion (s n : ℕ) :
    coeff n (evenExpansion (logSeries s)) = if Even n then evenH (s+1) n else 0 := by
  obtain ⟨k,hk | hk⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  · subst n
    rw [coeff_evenExpansion,if_pos (even_two_mul _),logSeries,coeff_mk,← mul_assoc,
      ← pow_add,show k+k=2*k by omega,pow_mul]
    norm_num
  · subst n
    rw [coeff_evenExpansion_odd,if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one _))]

private theorem expansion_lucas (s p : ℕ) (hp : p.Prime) (ho : Odd p) :
    Small p (C (p:ℚ)*evenExpansion (logSeries s) -
      low p (seed s)*expand p hp.ne_zero (evenExpansion (logSeries s))) := by
  intro n hn
  rw [map_sub,coeff_C_mul,low,HarmonicDigits.coeff_trunc_expand,coeff_seed,expansion,expansion]
  have h := evenH_lucas (s+1) p n hp ho (Nat.succ_pos _) hn
  by_cases hb : Even (n%p)
  · have he : Even n ↔ Even (n/p) := by
      have hh := Nat.div_add_mod n p
      have h' : Even n ↔ Even (p*(n/p)+n%p) := by rw [hh]
      simpa only [Nat.even_add,hb,iff_true,Nat.even_mul,Nat.not_even_iff_odd.mpr ho,false_or] using h'
    simp only [he]
    split_ifs
    · exact h
    · simp
  · obtain ⟨k,hk⟩ := odd_iff_exists_bit1.mp (Nat.not_even_iff_odd.mp hb)
    rw [hk,signed_odd,Int.cast_zero,zero_mul,sub_zero] at h ⊢
    split_ifs
    · exact h
    · simp

private theorem seed_small (s p : ℕ) (hp : p.Prime) :
    Small p (seed s - low p (seed s) * expand p hp.ne_zero (seed s)) := by
  let : Fact p.Prime := ⟨hp⟩
  intro n _
  rw [map_sub,low,coeff_seed,HarmonicDigits.coeff_trunc_expand,coeff_seed,coeff_seed]
  have hz : (signedRow (s+1) n : ZMod p) =
      (signedRow (s+1) (n%p) : ZMod p)*(signedRow (s+1) (n/p) : ZMod p) := by
    simpa only [Nat.div_add_mod,mul_comm] using
      signed_lucas hp (Nat.succ_pos s) (n/p) (n%p) (Nat.mod_lt _ hp.pos)
  have hd : (p:ℤ) ∣ (signedRow (s+1) n)-
      (signedRow (s+1) (n%p))*(signedRow (s+1) (n/p)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_sub,Int.cast_mul,sub_eq_zero] using hz
  simpa only [Int.cast_sub,Int.cast_mul] using (padicNorm.int_lt_one_iff _).mpr hd

private theorem expanded_bounded (s p : ℕ) (hp : p.Prime) :
    Bounded p (expand p hp.ne_zero (evenExpansion (logNormalized s))) := by
  let : Fact p.Prime := ⟨hp⟩
  have he : evenExpansion (logNormalized s) = evenExpansion (logSeries s) * inverse s := by
    rw [← log_seed_normalized,map_mul,← seed_expansion,mul_right_comm,seed_inverse,one_mul]
  apply expanded hp
  intro n hn
  rw [he,coeff_mul]
  apply padicNorm.sum_le' _ zero_le_one
  rintro ⟨i,j⟩ hij
  have he' : i+j=n := mem_antidiagonal.mp hij
  rw [padicNorm.mul,expansion]
  split_ifs
  · exact mul_le_one₀ (evenH_before _ _ _ hp (by omega))
      (padicNorm.nonneg _) (inverse_integral _ _ _ hp)
  · simp

private theorem normalized_small (s p : ℕ) (hp : p.Prime) (ho : Odd p) :
    Small p (C (p:ℚ)*evenExpansion (logNormalized s) -
      expand p hp.ne_zero (evenExpansion (logNormalized s))) := by
  have hi : Bounded p (inverse s) := fun n _ ↦ inverse_integral s p n hp
  have h := hi.mul_small hp ((expansion_lucas s p hp ho).sub hp
    ((seed_small s p hp).mul hp (expanded_bounded s p hp)))
  rw [← log_seed_normalized,map_mul,← seed_expansion,map_mul] at h
  convert h using 1
  linear_combination (expand p hp.ne_zero (evenExpansion (logNormalized s)) -
    C (p:ℚ)*evenExpansion (logNormalized s)) * inverse_seed s

theorem log_normalized_lucas (s p n : ℕ) (hp : p.Prime) (ho : Odd p) (hn : 2*n < p^2) :
    padicNorm p ((p:ℚ)*coeff n (logNormalized s) -
      if p ∣ n then coeff (n/p) (logNormalized s) else 0) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := normalized_small s p hp ho (2*n) hn
  rw [map_sub,coeff_C_mul,coeff_evenExpansion,coeff_expand] at h
  have hu : padicNorm p ((-1:ℚ)^n) = 1 := by
    rcases neg_one_pow_eq_or ℚ n with he | he <;> rw [he] <;> simp
  rw [← one_mul (padicNorm p _),← hu,← padicNorm.mul,hu]
  by_cases hd : p ∣ n
  · rw [if_pos (hd.mul_left 2), Nat.mul_div_assoc 2 hd,coeff_evenExpansion] at h
    have hs : (-1:ℚ)^n = (-1:ℚ)^(n/p) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hd,pow_mul,ho.neg_one_pow]
    rw [if_pos hd,mul_sub,mul_left_comm _ (p:ℚ),hs]
    rwa [hs] at h
  · have hnd : ¬p ∣ 2*n := fun hh ↦ hd (ho.coprime_two_right.dvd_of_dvd_mul_left hh)
    rw [if_neg hnd,sub_zero] at h
    rw [if_neg hd,sub_zero,mul_left_comm]
    exact h

end
end BinomialPowerSums.SignedFreedom.Digits
