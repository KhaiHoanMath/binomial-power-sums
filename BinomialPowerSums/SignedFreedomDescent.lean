import BinomialPowerSums.SignedFreedomInitial
import BinomialPowerSums.CoincidentSignedCoordinates

/-!
# Descending the corrected row to the recurrence variable

Substitution of `-X²` identifies the full variable correction with a
quadratic expression in the first alternating companion and the
normalized odd row. We divide by the scalar at the first prime.
-/

namespace BinomialPowerSums.SignedFreedom.Digits

open PowerSeries Companions LucasRelations Coincident SignedHarmonicDigits
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 500000

def evenExpansion : ℚ⟦X⟧ →+* ℚ⟦X⟧ :=
  (expand 2 (by decide)).toRingHom.comp (rescale (-1))

theorem coeff_evenExpansion (f : ℚ⟦X⟧) (n : ℕ) :
    coeff (2*n) (evenExpansion f) = (-1:ℚ)^n*coeff n f := by
  simp only [evenExpansion,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe,coeff_expand_mul,coeff_rescale]

theorem coeff_evenExpansion_odd (f : ℚ⟦X⟧) (n : ℕ) :
    coeff (2*n+1) (evenExpansion f) = 0 := by
  change coeff (2*n+1) (expand 2 (by decide) (rescale (-1) f)) = 0
  apply coeff_expand_of_not_dvd
  intro h
  obtain ⟨k,hk⟩ := h
  omega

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
    SignedHarmonicDigits.harmonic s = evenExpansion (HalfBlocks.H s)*X := by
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


theorem inv_expansion (s : ℕ) : inverse s = evenExpansion (halfInverse s) := by
  have h : seed s * evenExpansion (halfInverse s) = 1 := by
    rw [seed_expansion,←map_mul,half_seed_inverse,map_one]
  calc
    _ = inverse s * (seed s * evenExpansion (halfInverse s)) := by rw [h,mul_one]
    _ = _ := by rw [←mul_assoc,inverse_seed,one_mul]

private theorem even_expansion (s : ℕ) :
    S (s+1) 2 = evenExpansion (HalfBlocks.row s 1) := by
  ext n
  obtain ⟨k,hk | hk⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  · subst n
    rw [S,coeff_mk,coeff_evenExpansion,HalfBlocks.row,coeff_mk,
      alternatingCompanion,alternatingSeries,show (-1:ℚ⟦X⟧)^k=C ((-1:ℚ)^k) by simp,
      coeff_C_mul,←mul_assoc,←pow_add,show k+k=2*k by omega,pow_mul]
    norm_num
  · subst n
    rw [S,coeff_mk,coeff_evenExpansion_odd]
    have h := congrArg (coeff 2)
      (row_reflection (-1) (by norm_num) (s+1) (2*k+1) reciprocalWeight)
    simp only [coeff_rescale,show (-1:ℤ)^(2*k+1) = -1 from
      Odd.neg_one_pow (odd_two_mul_add_one _),Int.cast_neg,Int.cast_one,
      neg_one_mul,map_neg] at h
    norm_num at h
    linarith

private theorem expansion_C (c : ℚ) : evenExpansion (C c) = C c := by
  have h : rescale (-1:ℚ) (C c) = C c := by
    ext n
    rw [coeff_rescale,coeff_C]
    split_ifs with h
    · simp [h]
    · simp
  simp [evenExpansion,h,expand_C]

private theorem expansion_X : evenExpansion X = -X^2 := by
  simp [evenExpansion]

def Y (s : ℕ) : ℚ⟦X⟧ :=
  C (8:ℚ) * (halfInverse s * HalfBlocks.row s 1) -
    C (((s+1:ℕ):ℚ)-3) * X * (halfNormalized s)^2

theorem full_expansion (s : ℕ) : full s = evenExpansion (Y s) := by
  have he : S (s+1) 0 = seed s := by ext n; rw [coeff_S_zero,coeff_seed]
  have ho : S (s+1) 1 = evenExpansion (HalfBlocks.H s)*X := harmonic_expansion s
  unfold full Z Y halfNormalized
  rw [he,ho,even_expansion]
  simp only [map_sub,map_mul,map_pow,expansion_X,expansion_C]
  rw [←inv_expansion]
  linear_combination (C (8:ℚ) * inverse s * evenExpansion (HalfBlocks.row s 1)) * inverse_seed s

def corrected (s : ℕ) := C (lead (s+1))⁻¹ * Y s

theorem scaled (s n : ℕ) :
    coeff n (corrected s) = (lead (s+1))⁻¹ * ((-1:ℚ)^n * coeff (2*n) (full s)) := by
  rw [corrected,coeff_C_mul,full_expansion,coeff_evenExpansion,←mul_assoc ((-1:ℚ)^n),←pow_add,
    show n+n=2*n by omega,pow_mul]
  norm_num

end
end BinomialPowerSums.SignedFreedom.Digits
