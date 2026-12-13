import BinomialPowerSums.CoincidentOddCentral
import BinomialPowerSums.CoincidentSignedHalfNormalized

/-! # Infinite-exponent asymptotics of the actual odd harmonic quotients -/
namespace BinomialPowerSums.Coincident.OddHarmonicRank
open Finset Filter PowerSeries Companions HarmonicRank SignedHarmonicDigits
open scoped Topology PowerSeries
noncomputable section

def raw (r n : ℕ) : ℚ :=
  ∑ k ∈ range (2*n+1+1), ((2*n+1).choose k:ℚ)^r * weight n k

def quotient (s : ℕ) : ℚ⟦X⟧ := mk (raw (s+1)) * halfInverse s

private theorem side_one (w : ℕ → ℚ) (n : ℕ) :
    coeff 1 (side w n) = ∑ i ∈ range n, w i := by
  induction n with
  | zero => simp [side,coeff_one]
  | succ n ih =>
    rw [show side w (n+1) = side w n * geometric (w n) by simp [side,prod_range_succ],
      coeff_one_mul,ih,coeff_geometric,pow_one,sum_range_succ]
    simp [side]

theorem odd_raw (r n : ℕ) : oddCompanion r n = (r:ℚ)*raw r n := by
  rw [oddCompanion,row,map_sum,raw,mul_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  have he (a : ℤ) : (a:ℚ⟦X⟧) = C (a:ℚ) := by simp
  rw [he,coeff_C_mul,coeff_one_pow,coeff_one_mul]
  rw [side_one,side_one]
  simp only [map_mul,side,map_prod,constantCoeff_geometric,prod_const_one,
    one_pow,mul_one,Finset.sum_neg_distrib]
  simp only [weight,harmonicSum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,pow_add]
  ring

theorem halfReduced_eq (s : ℕ) : halfReduced s = quotient s := by
  have hH : HalfBlocks.H s = C ((s:ℚ)+1)*mk (raw (s+1)) := by
    ext n
    rw [HalfBlocks.H,coeff_mk,odd_raw,coeff_C_mul,coeff_mk,Nat.cast_add,Nat.cast_one]
  rw [halfReduced,halfNormalized,hH,← mul_assoc,← mul_assoc,← map_mul]
  have hs : (s:ℚ)+1≠0 := by positivity
  rw [one_div_mul_cancel hs,map_one,one_mul]
  rfl

theorem seed_quotient (s : ℕ) : HalfBlocks.F s * quotient s = mk (raw (s+1)) := by
  rw [quotient,mul_left_comm,half_seed_inverse,mul_one]

theorem quotient_recurrence (s n : ℕ) : coeff n (quotient s) = raw (s+1) n -
    ∑ ij ∈ (antidiagonal n).erase (0,n),
      (alternating (s+1) ij.1:ℚ)*coeff ij.2 (quotient s) := by
  have h := congrArg (coeff n) (seed_quotient s)
  rw [coeff_mul,coeff_mk,← sum_erase_add _ _ (mem_antidiagonal.mpr (by simp) :
    (0,n) ∈ antidiagonal n)] at h
  simp only [HalfBlocks.F,coeff_mk,alternating_zero,Int.cast_one,one_mul] at h
  exact eq_sub_of_add_eq' h

theorem raw_limit (n : ℕ) :
    Tendsto (fun r : ℕ => (raw r n:ℝ)/(peak (2*n+1):ℝ)^r)
      atTop (𝓝 (leading n)) := by
  simpa only [raw,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,leading] using
    weighted_limit (2*n+1) (fun k => (weight n k:ℝ))

def seedLeading (n : ℕ) : ℝ :=
  ∑ k ∈ range (2*n+1), if (2*n).choose k=peak (2*n) then (-1:ℝ)^(n+k) else 0

theorem seed_limit (n : ℕ) :
    Tendsto (fun r : ℕ => (alternating r n:ℝ)/(peak (2*n):ℝ)^r)
      atTop (𝓝 (seedLeading n)) := by
  convert weighted_limit (2*n) (fun k => (-1:ℝ)^(n+k)) using 1
  · ext r
    simp only [alternating,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,
      Int.cast_one,Int.cast_natCast]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [pow_add]
    ring
  · rfl

/-- Convolution with the inverse alternating seed leaves the dominant
odd central-binomial term unchanged. -/
theorem quotient_limit (n : ℕ) :
    Tendsto (fun s : ℕ => ((coeff n (quotient s):ℚ):ℝ)/(peak (2*n+1):ℝ)^(s+1))
      atTop (𝓝 (leading n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hterm (ij : ℕ × ℕ) (hij : ij ∈ (antidiagonal n).erase (0,n)) :
        Tendsto (fun s : ℕ => ((alternating (s+1) ij.1:ℝ) *
          ((coeff ij.2 (quotient s):ℚ):ℝ))/(peak (2*n+1):ℝ)^(s+1)) atTop (𝓝 0) := by
      obtain ⟨hne,hm⟩ := mem_erase.mp hij
      have he : ij.1+ij.2=n := mem_antidiagonal.mp hm
      have hi : 0 < ij.1 := by
        by_contra h
        have hz : ij.1=0 := by omega
        apply hne
        ext <;> simp_all
      have hlt : ij.2<n := by omega
      have hbase : (peak (2*ij.1):ℝ)*peak (2*ij.2+1) < peak (2*n+1) := by
        have hp := peak_mul_lt (show 0<2*ij.1 by omega) (show 0<2*ij.2+1 by omega)
        rw [show 2*ij.1+(2*ij.2+1)=2*n+1 by omega] at hp
        exact_mod_cast hp
      have hp : (0:ℝ)<peak (2*n+1) := by exact_mod_cast peak_pos (2*n+1)
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ)≤((peak (2*ij.1):ℝ)*peak (2*ij.2+1))/peak (2*n+1) by positivity)
        ((div_lt_one hp).mpr hbase)).comp (tendsto_add_atTop_nat 1)
      have ht := (((seed_limit ij.1).comp (tendsto_add_atTop_nat 1)).mul (ih ij.2 hlt)).mul hpow
      simp only [mul_zero] at ht
      convert ht using 1
      ext s
      dsimp only [Function.comp_apply]
      have ha : (peak (2*ij.1):ℝ)≠0 := by exact_mod_cast (peak_pos (2*ij.1)).ne'
      have hb : (peak (2*ij.2+1):ℝ)≠0 := by exact_mod_cast (peak_pos (2*ij.2+1)).ne'
      rw [div_pow,mul_pow]
      field_simp
    have hs := tendsto_finsetSum ((antidiagonal n).erase (0,n)) hterm
    simp only [sum_const_zero] at hs
    have hh := ((raw_limit n).comp (tendsto_add_atTop_nat 1)).sub hs
    simp only [sub_zero] at hh
    convert hh using 1
    ext s
    rw [quotient_recurrence]
    simp only [Function.comp_apply,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,
      sub_div,sum_div]

end
end BinomialPowerSums.Coincident.OddHarmonicRank
