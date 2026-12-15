import BinomialPowerSums.SignedCompleteLaw

/-!
# Separation of the two signed harmonic multipliers

The even coefficients of the first multiplier give the logarithmic
moment ratios. The second has no even coefficients and its odd
coefficients give the normalized odd companions.
-/

namespace BinomialPowerSums.SignedComplete

open PowerSeries Finset Filter Companions LucasRelations Coincident SignedHarmonicDigits
  SignedFreedom SignedFreedom.Digits
open scoped PowerSeries
noncomputable section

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

private theorem side_one (w : ℕ → ℚ) (n : ℕ) :
    coeff 1 (side w n) = ∑ i ∈ range n, w i := by
  induction n with
  | zero => simp [side,coeff_one]
  | succ n ih =>
    rw [show side w (n+1) = side w n * geometric (w n) by simp [side,prod_range_succ],
      coeff_one_mul,ih,coeff_geometric,pow_one,sum_range_succ]
    simp [side]

private theorem raw_odd (s n : ℕ) :
    rawCoefficient s (2*n+1) = (-1:ℚ)^n*oddCompanion (s+1) n := by
  unfold oddCompanion rawCoefficient
  rw [← mul_assoc,← pow_add,show n+n=2*n by omega,pow_mul]
  norm_num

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



theorem odd_profile (s : ℕ) :
    inverse s * mk (oddH (s+1)) = evenExpansion (halfNormalized s) * X := by
  have he : mk (oddH (s+1)) = SignedHarmonicDigits.harmonic s := by
    ext n
    rw [coeff_mk,coeff_harmonic,rawCoefficient,row,map_sum,oddH,Digits.harmonic]
    apply sum_congr rfl
    intro k _
    have he (a : ℤ) : (a:ℚ⟦X⟧) = C (a:ℚ) := by simp
    rw [he,coeff_C_mul,coeff_one_pow,coeff_one_mul,side_one,side_one]
    simp only [map_mul,side,map_prod,constantCoeff_geometric,prod_const_one,
      one_pow,mul_one,Finset.sum_neg_distrib,Int.cast_mul,Int.cast_pow,Int.cast_neg,
      Int.cast_one,Int.cast_natCast,sub_eq_add_neg,id]
  rw [he,harmonic_expansion,inv_expansion,halfNormalized,map_mul,mul_left_comm,mul_assoc]

theorem profile_independent {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (hs : ∀ i, 3 ≤ e i) (hi : Function.Injective e) :
    LinearIndependent ℚ (fun i : ι × Bool ↦ inverse (e i.1) * profile (e i.1) i.2) := by
  rw [Fintype.linearIndependent_iff]
  intro a h
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool,profile,if_true,Bool.false_eq_true,if_false] at h
  have h₀ : ∀ i, a (i,false) = 0 := by
    apply Fintype.linearIndependent_iff.mp (log_normalized_independent e hs hi)
    ext n
    apply mul_left_cancel₀ (show (-1:ℚ)^n ≠ 0 by simp)
    have hh := congrArg (coeff (2*n)) h
    simp only [map_sum,map_add,coeff_smul,smul_eq_mul,odd_low_even,mul_zero,zero_add,
      log_low_even,map_zero] at hh
    simp only [map_sum,coeff_smul,smul_eq_mul,mul_sum,map_zero,mul_zero]
    simpa only [mul_left_comm] using hh
  have h₁ : ∀ i, a (i,true) * ((e i:ℚ)+1) = 0 := by
    apply Fintype.linearIndependent_iff.mp (reduced_independent e hs hi)
    have he (s : ℕ) : C ((s:ℚ)+1) * halfReduced s = halfNormalized s := by
      rw [halfReduced,←mul_assoc,←map_mul,mul_one_div_cancel (by positivity),map_one,one_mul]
    simp only [h₀,zero_smul,add_zero,odd_profile] at h
    ext n
    apply mul_left_cancel₀ (show (-1:ℚ)^n ≠ 0 by simp)
    have hh := congrArg (coeff (2*n+1)) h
    simp only [map_sum,coeff_smul,smul_eq_mul,coeff_succ_mul_X,coeff_evenExpansion,
      ←he,coeff_C_mul,map_zero] at hh
    simp only [map_sum,coeff_smul,smul_eq_mul,mul_sum,map_zero,mul_zero]
    simpa only [mul_left_comm,mul_assoc] using hh
  rintro ⟨i,_|_⟩
  · exact h₀ i
  · exact (mul_eq_zero.mp (h₁ i)).resolve_right (by positivity)

end
end BinomialPowerSums.SignedComplete
