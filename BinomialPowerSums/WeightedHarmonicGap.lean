import BinomialPowerSums.OrdinaryConcentration
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Vanishing of the squared harmonic difference in a binomial row -/

namespace BinomialPowerSums.Companions

open Finset Filter Topology

/-- The rational harmonic sums increase with the cutoff. -/
theorem harmonic_mono : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

/-- Bounding each omitted reciprocal by the first one controls the harmonic difference. -/
theorem harmonic_gap_le (k j : ℕ) :
    (harmonic (k+j):ℝ)-harmonic k ≤ (j:ℝ)/((k:ℝ)+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show k+(j+1)=(k+j)+1 by omega,harmonic_succ]
    push_cast
    have h : ((k:ℝ)+j+1)⁻¹ ≤ ((k:ℝ)+1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    rw [add_div,one_div]
    linarith

private theorem pointwise_gap_ordered (k l : ℕ) (hkl : k ≤ l) (hn : 0 < k+l) :
    ((k+l:ℕ):ℝ)*|(harmonic k:ℝ)-harmonic l| ≤
      4*(1+Real.log ((k+l:ℕ):ℝ))*|(k:ℝ)-l| := by
  have hle : (harmonic k:ℝ) ≤ harmonic l := by exact_mod_cast harmonic_mono hkl
  have hk' : (k:ℝ) ≤ l := by exact_mod_cast hkl
  rw [abs_of_nonpos (sub_nonpos.mpr hle),abs_of_nonpos (sub_nonpos.mpr hk')]
  have hn1 : (1:ℝ) ≤ ((k+l:ℕ):ℝ) := by exact_mod_cast hn
  have hlog := Real.log_nonneg hn1
  have hdiff := harmonic_gap_le k (l-k)
  rw [Nat.add_sub_of_le hkl,Nat.cast_sub hkl] at hdiff
  have hgap : ((harmonic l:ℝ)-harmonic k)*((k:ℝ)+1) ≤ (l:ℝ)-k :=
    (le_div_iff₀ (by positivity)).mp hdiff
  have hdiff0 : 0 ≤ (harmonic l:ℝ)-harmonic k := sub_nonneg.mpr hle
  have hk0 : 0 ≤ (harmonic k:ℝ) := by exact_mod_cast (show 0 ≤ harmonic k by simpa using harmonic_mono (Nat.zero_le k))
  have hbig : (harmonic l:ℝ)-harmonic k ≤ 1+Real.log ((k+l:ℕ):ℝ) := by
    have h := harmonic_le_one_add_log (k+l)
    have hl : (harmonic l:ℝ) ≤ harmonic (k+l) := by exact_mod_cast harmonic_mono (Nat.le_add_left l k)
    linarith
  by_cases hmid : ((k+l:ℕ):ℝ) ≤ 4*((k:ℝ)+1)
  · have h := mul_le_mul_of_nonneg_right hmid hdiff0
    nlinarith [mul_nonneg hlog (sub_nonneg.mpr hk')]
  · have hdist : ((k+l:ℕ):ℝ) ≤ 4*((l:ℝ)-k) := by push_cast at *; linarith
    have h := mul_le_mul hdist hbig hdiff0 (by linarith)
    linarith

private theorem pointwise_gap (k l : ℕ) (hn : 0 < k+l) :
    ((k+l:ℕ):ℝ)*|(harmonic k:ℝ)-harmonic l| ≤
      4*(1+Real.log ((k+l:ℕ):ℝ))*|(k:ℝ)-l| := by
  rcases le_total k l with h|h
  · exact pointwise_gap_ordered k l h hn
  · simpa only [Nat.add_comm l k,abs_sub_comm (harmonic l:ℝ),abs_sub_comm (l:ℝ)]
      using pointwise_gap_ordered l k h (by omega)

/-- Explicit concentration estimate for the second harmonic-gap moment. -/
theorem ordinary_weighted_harmonicGap_bound (s n : ℕ) (hn : 0<n) :
    (∑ k ∈ range (n+1), (n.choose k:ℝ)^(s+1) *
      ((harmonic k:ℝ)-harmonic (n-k))^2) / (ordinary (s+1) n:ℝ) ≤ 16*(1+Real.log n)^2/n := by
  let S (n : ℕ) := ∑ k ∈ range (n+1), (n.choose k:ℝ)^(s+1) *
    ((harmonic k:ℝ)-harmonic (n-k))^2
  change S n / _ ≤ _
  have hp : 0 < (ordinary (s+1) n:ℝ) := by exact_mod_cast ordinary_pos (s+1) n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : (n:ℝ)^2*S n ≤ 16*(1+Real.log n)^2 *
      ((n:ℝ)*ordinary (s+1) n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (ordinary_variance_bound s n) (by positivity))
    simp only [S,mul_sum]
    apply sum_le_sum
    intro k hk
    have hkn : k ≤ n := by have := mem_range.mp hk; omega
    have h := pointwise_gap k (n-k) (by omega)
    rw [Nat.add_sub_of_le hkn,Nat.cast_sub hkn,show (k:ℝ)-(n-k)=2*k-n by ring] at h
    have hsq := pow_le_pow_left₀ (mul_nonneg hn'.le (abs_nonneg _)) h 2
    simp only [mul_pow,sq_abs] at hsq
    nlinarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ (n.choose k:ℝ)^(s+1) by positivity)]
  apply (div_le_div_iff₀ hp hn').mpr
  apply le_of_mul_le_mul_left _ hn'
  nlinarith

/-- The term from the first logarithmic derivative in the second deformation
coefficient has weighted mean tending to zero for every positive exponent. -/
theorem ordinary_weighted_harmonicGap_tendsto (s : ℕ) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range (n+1), (n.choose k:ℝ)^(s+1) *
      ((harmonic k:ℝ)-harmonic (n-k))^2) / (ordinary (s+1) n:ℝ)) atTop (𝓝 0) := by
  let S (n : ℕ) := ∑ k ∈ range (n+1), (n.choose k:ℝ)^(s+1) *
    ((harmonic k:ℝ)-harmonic (n-k))^2
  have hb (n : ℕ) (hn : 0<n) : S n / (ordinary (s+1) n:ℝ) ≤ 16*(1+Real.log n)^2/n :=
    ordinary_weighted_harmonicGap_bound s n hn
  have hlog (j : ℕ) : Tendsto (fun n : ℕ ↦ Real.log (n:ℝ)^j/(n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hlim := (((hlog 0).add ((hlog 1).const_mul 2)).add (hlog 2)).const_mul 16
  have he (n : ℕ) : 16*(1+Real.log (n:ℝ))^2/(n:ℝ) =
      16*(Real.log n^0/n+2*(Real.log n^1/n)+Real.log n^2/n) := by ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ ↦ 16*(1+Real.log (n:ℝ))^2/n) atTop (𝓝 0) by
      simp_rw [he]; simpa only [mul_zero,add_zero] using hlim)
  · filter_upwards with n
    positivity
  · exact (eventually_gt_atTop 0).mono hb

end BinomialPowerSums.Companions
