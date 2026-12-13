import BinomialPowerSums.CoincidentSignedNormalized
import BinomialPowerSums.CoincidentSignedHalfNormalized
import BinomialPowerSums.CoincidentOddDigitLaw

/-! # Passing signed harmonic digits to the actual half-indexed quotient -/
namespace BinomialPowerSums.Coincident.SignedHarmonicDigits
open PowerSeries Companions LucasRelations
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

theorem raw_even (s n : ℕ) : rawCoefficient s (2*n) = 0 := by
  have h := congrArg (coeff 1)
    (row_reflection (-1) (by norm_num) (s+1) (2*n) reciprocalWeight)
  have he : (-1:ℤ)^(2*n) = 1 := by rw [pow_mul]; norm_num
  simp only [coeff_rescale,pow_one,neg_one_mul,he,Int.cast_one,one_mul] at h
  change rawCoefficient s (2*n) = 0
  dsimp [rawCoefficient]
  linarith

private theorem raw_odd (s n : ℕ) :
    rawCoefficient s (2*n+1) = (-1:ℚ)^n*oddCompanion (s+1) n := by
  unfold oddCompanion rawCoefficient
  rw [← mul_assoc,← pow_add,show n+n=2*n by omega,pow_mul]
  norm_num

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

private theorem harmonic_expansion (s : ℕ) :
    harmonic s = evenExpansion (HalfBlocks.H s)*X := by
  ext n
  obtain ⟨k,hk | hk⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  · subst n
    rw [coeff_harmonic,raw_even,← pow_one (X : ℚ⟦X⟧),coeff_mul_X_pow']
    split_ifs with hk
    · obtain ⟨l,hl⟩ : ∃ l, 2*k-1=2*l+1 := ⟨k-1,by omega⟩
      rw [hl,coeff_evenExpansion_odd]
    · rfl
  · subst n
    rw [coeff_harmonic,raw_odd,← pow_one (X : ℚ⟦X⟧),coeff_mul_X_pow,
      coeff_evenExpansion]
    simp only [HalfBlocks.H,coeff_mk]

private theorem normalized_expansion (s : ℕ) :
    normalized s = evenExpansion (halfNormalized s)*X := by
  have h : seed s * (evenExpansion (halfNormalized s)*X) = harmonic s := by
    rw [seed_expansion,← mul_assoc,← map_mul,half_seed_normalized,harmonic_expansion]
  calc
    normalized s = inverse s * harmonic s := by rw [normalized,mul_comm]
    _ = inverse s * (seed s * (evenExpansion (halfNormalized s)*X)) := by rw [h]
    _ = evenExpansion (halfNormalized s)*X := by rw [← mul_assoc,inverse_seed,one_mul]

theorem coeff_normalized_odd (s n : ℕ) :
    coeff (2*n+1) (normalized s) = (-1:ℚ)^n*coeff n (halfNormalized s) := by
  rw [normalized_expansion,← pow_one (X : ℚ⟦X⟧),coeff_mul_X_pow,coeff_evenExpansion]

private theorem odd_division {p n : ℕ} (hp : 0 < p) (ho : Odd p)
    (hd : p ∣ 2*n+1) :
    (2*n+1)/p = 2*(n/p)+1 ∧ n=p*(n/p)+(p-1)/2 := by
  obtain ⟨q,hq⟩ := hd
  have hqo : Odd q := Nat.Odd.of_mul_right
    (show Odd (p*q) from hq ▸ odd_two_mul_add_one n)
  obtain ⟨a,ha⟩ := odd_iff_exists_bit1.mp hqo
  obtain ⟨m,hm⟩ := odd_iff_exists_bit1.mp ho
  have hmp : m < p := by omega
  have he : n=p*a+m := by nlinarith [hq]
  have hn : n/p=a := by rw [he,Nat.mul_add_div hp,Nat.div_eq_of_lt hmp,Nat.add_zero]
  rw [hn]
  constructor
  · rw [hq,Nat.mul_div_cancel_left _ hp,ha]
  · rw [he]; omega

/-- The actual odd quotient reproduces its high half-digit, with the
common quadratic-residue sign determined by the odd prime. -/
theorem half_normalized_lucas (s p n : ℕ) (hp : p.Prime) (ho : Odd p)
    (hn : 2*n+1 < p^2) :
    padicNorm p ((p:ℚ)*coeff n (halfNormalized s) -
      (-1:ℚ)^((p-1)/2)*(if p ∣ 2*n+1 then coeff (n/p) (halfNormalized s) else 0)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := normalized_lucas s p (2*n+1) hp ho hn
  rw [coeff_normalized_odd] at h
  have hu : padicNorm p ((-1:ℚ)^n) = 1 := by
    rcases neg_one_pow_eq_or ℚ n with he | he <;> rw [he] <;> simp
  by_cases hd : p ∣ 2*n+1
  · rw [if_pos hd] at h ⊢
    obtain ⟨hq,he⟩ := odd_division hp.pos ho hd
    rw [hq,coeff_normalized_odd] at h
    have hs : (-1:ℚ)^n*(-1:ℚ)^((p-1)/2) = (-1:ℚ)^(n/p) := by
      conv_lhs => rw [he,pow_add,pow_mul,ho.neg_one_pow]
      rw [mul_assoc,← pow_add,show (p-1)/2+(p-1)/2=2*((p-1)/2) by omega,pow_mul]
      norm_num
    have hx : (-1:ℚ)^n*((p:ℚ)*coeff n (halfNormalized s)-
        (-1:ℚ)^((p-1)/2)*coeff (n/p) (halfNormalized s)) =
        (p:ℚ)*((-1:ℚ)^n*coeff n (halfNormalized s))-
          (-1:ℚ)^(n/p)*coeff (n/p) (halfNormalized s) := by
      rw [mul_sub,← mul_assoc _ _ (coeff (n/p) (halfNormalized s)),hs]
      ring
    rwa [← hx,padicNorm.mul,hu,one_mul] at h
  · rw [if_neg hd,mul_zero,sub_zero]
    rw [if_neg hd,sub_zero,mul_left_comm,padicNorm.mul,hu,one_mul] at h
    exact h

theorem half_normalized_law (s : ℕ) : OddDigitLaw.EventualLaw (halfNormalized s) := by
  filter_upwards [Filter.eventually_gt_atTop 2] with p hlarge hp n hn
  exact half_normalized_lucas s p n hp (hp.odd_of_ne_two (by omega)) hn

theorem half_reduced_law (s : ℕ) : OddDigitLaw.EventualLaw (halfReduced s) := by
  simpa only [halfReduced,PowerSeries.smul_eq_C_mul] using
    (half_normalized_law s).smul (1/((s:ℚ)+1))

theorem half_affine_law (s : ℕ) : OddDigitLaw.EventualLaw (halfAffine s) :=
  (half_reduced_law s).sub (half_reduced_law 3)

end
end BinomialPowerSums.Coincident.SignedHarmonicDigits
