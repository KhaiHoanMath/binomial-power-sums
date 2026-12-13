import BinomialPowerSums.CoincidentCentralBounds
import BinomialPowerSums.CoincidentHarmonicNormalized
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Dominant exponential terms of normalized harmonic coefficients

The exponent tends to infinity while the coefficient index is fixed.
Division by the seed only introduces smaller exponential bases, by the
strict central-binomial inequality proved in `CoincidentCentralBounds`.
-/

namespace BinomialPowerSums.Coincident.HarmonicRank
open Finset Filter PowerSeries Companions HarmonicDigits
open scoped Topology PowerSeries
noncomputable section

def harmonicWeight (n k : ℕ) : ℚ :=
  (∑ i ∈ range n, reciprocalWeight i) - ∑ i ∈ range k, reciprocalWeight i

theorem harmonicWeight_nonneg {n k : ℕ} (hk : k ≤ n) : 0 ≤ harmonicWeight n k := by
  apply sub_nonneg.mpr
  apply sum_le_sum_of_subset_of_nonneg (range_mono hk)
  intro i _ _
  unfold reciprocalWeight
  positivity

theorem harmonicWeight_pos {n k : ℕ} (hk : k < n) : 0 < harmonicWeight n k := by
  apply sub_pos.mpr
  have hle : (∑ i ∈ range (k+1), reciprocalWeight i) ≤
      ∑ i ∈ range n, reciprocalWeight i := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono hk)
    intro i _ _
    unfold reciprocalWeight
    positivity
  rw [sum_range_succ] at hle
  have hp : 0 < reciprocalWeight k := by unfold reciprocalWeight; positivity
  linarith

def raw (r n : ℕ) : ℚ :=
  ∑ k ∈ range (n+1), (n.choose k : ℚ)^r * harmonicWeight n k

def quotient (r : ℕ) : ℚ⟦X⟧ := mk (raw r) * inverse r

theorem harmonic_eq (r : ℕ) : harmonic r = C (r:ℚ) * mk (raw r) := by
  ext n
  simp only [coeff_harmonic,coeff_C_mul,coeff_mk,harmonicCorrection,harmonicRow,
    raw,harmonicWeight]

theorem normalized_eq (r : ℕ) : normalized r = C (r:ℚ) * quotient r := by
  rw [normalized,harmonic_eq,mul_assoc]
  rfl

theorem seed_quotient (r : ℕ) : seed r * quotient r = mk (raw r) := by
  rw [quotient,mul_left_comm,seed_inverse,mul_one]

@[simp] theorem raw_zero (r : ℕ) : raw r 0 = 0 := by
  simp [raw,harmonicWeight]

@[simp] theorem quotient_zero (r : ℕ) : coeff 0 (quotient r) = 0 := by
  simp [quotient,coeff_zero_eq_constantCoeff,raw_zero]

theorem quotient_recurrence (r n : ℕ) :
    coeff n (quotient r) = raw r n -
      ∑ ij ∈ (antidiagonal n).erase (0,n),
        (ordinary r ij.1 : ℚ) * coeff ij.2 (quotient r) := by
  have h := congrArg (coeff n) (seed_quotient r)
  rw [coeff_mul,coeff_mk,← sum_erase_add _ _ (mem_antidiagonal.mpr (by simp) :
    (0,n) ∈ antidiagonal n)] at h
  simp only [coeff_seed,ordinary_zero,Nat.cast_one,one_mul] at h
  exact eq_sub_of_add_eq' h

/-- Coefficient of the largest exponential base before division. -/
def leading (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), if n.choose k = peak n then (harmonicWeight n k : ℝ) else 0

theorem leading_pos {n : ℕ} (hn : 0 < n) : 0 < leading n := by
  refine Finset.sum_pos' ?_ ?_
  · intro k hk
    split_ifs
    · exact_mod_cast harmonicWeight_nonneg (mem_range_succ_iff.mp hk)
    · exact le_rfl
  · refine ⟨n/2,mem_range.mpr (by omega),?_⟩
    rw [if_pos (show n.choose (n/2) = peak n from rfl)]
    exact_mod_cast harmonicWeight_pos (by omega : n/2 < n)

theorem raw_limit (n : ℕ) :
    Tendsto (fun r : ℕ ↦ (raw r n : ℝ) / (peak n : ℝ)^r) atTop (𝓝 (leading n)) := by
  have hp : (0:ℝ) < peak n := by exact_mod_cast peak_pos n
  have h (k : ℕ) (hk : k ∈ range (n+1)) :
      Tendsto (fun r : ℕ ↦ ((n.choose k : ℝ)/(peak n : ℝ))^r *
        (harmonicWeight n k : ℝ)) atTop
        (𝓝 (if n.choose k = peak n then (harmonicWeight n k : ℝ) else 0)) := by
    by_cases he : n.choose k = peak n
    · simp only [he,div_self (ne_of_gt hp),one_pow,one_mul]
      exact tendsto_const_nhds
    · have hlt : n.choose k < peak n := lt_of_le_of_ne (choose_le_peak n k) he
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ (n.choose k : ℝ)/(peak n : ℝ) by positivity)
        ((div_lt_one hp).mpr (by exact_mod_cast hlt))
      simpa only [if_neg he,zero_mul] using ht.mul_const (harmonicWeight n k : ℝ)
  have hh := tendsto_finsetSum (range (n+1)) h
  convert hh using 1
  · ext r
    simp only [raw,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
      Finset.sum_div,div_pow]
    apply sum_congr rfl
    intro k _
    ring
  · rfl

theorem seed_limit (n : ℕ) :
    Tendsto (fun r : ℕ ↦ (ordinary r n : ℝ) / (peak n : ℝ)^r) atTop
      (𝓝 (∑ k ∈ range (n+1), if n.choose k = peak n then (1:ℝ) else 0)) := by
  have hp : (0:ℝ) < peak n := by exact_mod_cast peak_pos n
  have h (k : ℕ) (_hk : k ∈ range (n+1)) :
      Tendsto (fun r : ℕ ↦ ((n.choose k : ℝ)/(peak n : ℝ))^r) atTop
        (𝓝 (if n.choose k = peak n then (1:ℝ) else 0)) := by
    by_cases he : n.choose k = peak n
    · simp only [he,div_self (ne_of_gt hp),one_pow]
      exact tendsto_const_nhds
    · have hlt : n.choose k < peak n := lt_of_le_of_ne (choose_le_peak n k) he
      simpa only [if_neg he] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ (n.choose k : ℝ)/(peak n : ℝ) by positivity)
        ((div_lt_one hp).mpr (by exact_mod_cast hlt))
  have hh := tendsto_finsetSum (range (n+1)) h
  convert hh using 1
  ext r
  simp only [ordinary,Nat.cast_sum,Nat.cast_pow,Finset.sum_div,div_pow]

/-- Dividing by the seed does not change the dominant exponential term. -/
theorem quotient_limit (n : ℕ) :
    Tendsto (fun r : ℕ ↦ ((coeff n (quotient r) : ℚ) : ℝ) / (peak n : ℝ)^r)
      atTop (𝓝 (leading n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hterm (ij : ℕ × ℕ) (hij : ij ∈ (antidiagonal n).erase (0,n)) :
        Tendsto (fun r : ℕ ↦
          ((ordinary r ij.1 : ℝ) * ((coeff ij.2 (quotient r) : ℚ) : ℝ)) /
            (peak n : ℝ)^r) atTop (𝓝 0) := by
      obtain ⟨hne,hm⟩ := mem_erase.mp hij
      have he : ij.1 + ij.2 = n := mem_antidiagonal.mp hm
      have hi : 0 < ij.1 := by
        by_contra h
        have hz : ij.1 = 0 := by omega
        apply hne
        ext <;> simp_all
      by_cases hj : ij.2 = 0
      · simp only [hj,quotient_zero,Rat.cast_zero,mul_zero,zero_div]
        exact tendsto_const_nhds
      have hjpos : 0 < ij.2 := Nat.pos_of_ne_zero hj
      have hlt : ij.2 < n := by omega
      have hbase : (peak ij.1 : ℝ) * peak ij.2 < peak n := by
        exact_mod_cast (he ▸ peak_mul_lt hi hjpos)
      have hp : (0:ℝ) < peak n := by exact_mod_cast peak_pos n
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ ((peak ij.1 : ℝ)*peak ij.2)/peak n by positivity)
        ((div_lt_one hp).mpr hbase)
      have ht := ((seed_limit ij.1).mul (ih ij.2 hlt)).mul hpow
      simp only [mul_zero] at ht
      convert ht using 1
      ext r
      have ha : (peak ij.1 : ℝ) ≠ 0 := by exact_mod_cast (peak_pos ij.1).ne'
      have hb : (peak ij.2 : ℝ) ≠ 0 := by exact_mod_cast (peak_pos ij.2).ne'
      rw [div_pow,mul_pow]
      field_simp
    have hs := tendsto_finsetSum ((antidiagonal n).erase (0,n)) hterm
    simp only [sum_const_zero] at hs
    have hh := (raw_limit n).sub hs
    simp only [sub_zero] at hh
    convert hh using 1
    ext r
    rw [quotient_recurrence]
    simp only [Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,
      sub_div,sum_div]

end
end BinomialPowerSums.Coincident.HarmonicRank
