import BinomialPowerSums.WeightedHarmonicGap
import BinomialPowerSums.FourthCoefficient
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform local limits of harmonic factors near the center of Pascal's row -/

namespace BinomialPowerSums.Companions

open Finset Filter Topology

theorem harmonicPower_tendsto {d : ℕ} (hd : 1 < d) :
    Tendsto (fun n => (harmonicPower d n : ℝ)) atTop (𝓝 (∑' k : ℕ, 1/(k:ℝ)^d)) := by
  have H := ((Real.summable_one_div_nat_pow.mpr hd).hasSum.tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)
  apply H.congr
  intro n
  change (∑ i ∈ range (n+1), 1/(i:ℝ)^d) = _
  rw [sum_range_succ' (fun i : ℕ => 1/(i:ℝ)^d)]
  simp [harmonicPower, reciprocalWeight, one_div, show d ≠ 0 by omega]

private theorem harmonicPower_bound {d : ℕ} (hd : 1 < d) (k : ℕ) :
    0 ≤ (harmonicPower d k : ℝ) ∧ (harmonicPower d k : ℝ) ≤ ∑' i : ℕ, 1/(i:ℝ)^d := by
  have hm : Monotone (fun n => (harmonicPower d n : ℝ)) := by
    intro i j hij
    dsimp [harmonicPower, reciprocalWeight]
    push_cast
    apply sum_le_sum_of_subset_of_nonneg (range_mono hij)
    intro _ _ _
    positivity
  refine ⟨?_,ge_of_tendsto (harmonicPower_tendsto hd)
    (eventually_atTop.2 ⟨k,fun j hj => hm hj⟩)⟩
  dsimp [harmonicPower, reciprocalWeight]
  positivity

private theorem central_width_ratio :
    Tendsto (fun n : ℕ => (n:ℝ)^(3/4:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change (n:ℝ)^(-(1/4:ℝ)) = _
  rw [show -(1/4:ℝ) = (3/4:ℝ)-1 by norm_num, Real.rpow_sub (by positivity), Real.rpow_one]

private theorem center_contains (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, |2*(k:ℝ)-n| ≤ (n:ℝ)^(3/4:ℝ) →
      M ≤ k ∧ M ≤ n-k ∧ (n:ℝ)/4 ≤ k ∧ (n:ℝ)/4 ≤ (n-k:ℕ) := by
  have hε := central_width_ratio.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [hε, eventually_gt_atTop (4*M)] with n hwidth hn k hk h
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : (4:ℝ)*M < n := by exact_mod_cast hn
  have hw := (div_lt_iff₀ hnpos).mp hwidth
  rw [abs_le] at h
  have hk' : (n:ℝ)/4 ≤ k := by linarith
  have hl' : (n:ℝ)/4 ≤ (n-k:ℕ) := by rw [Nat.cast_sub hk]; linarith
  refine ⟨?_, ?_,hk',hl'⟩
  · exact_mod_cast (show (M:ℝ) ≤ k by linarith)
  · exact_mod_cast (show (M:ℝ) ≤ (n-k:ℕ) by linarith)

private theorem harmonic_gap_central_bound (k l : ℕ) (hkl : k ≤ l) :
    |(harmonic k:ℝ)-harmonic l| * ((k:ℝ)+1) ≤ |(k:ℝ)-l| := by
  have hep := harmonic_gap_le k (l-k)
  rw [Nat.add_sub_of_le hkl, Nat.cast_sub hkl] at hep
  have hk : (k:ℝ) ≤ l := by exact_mod_cast hkl
  have hh : (harmonic k:ℝ) ≤ harmonic l := by exact_mod_cast harmonic_mono hkl
  simpa only [abs_of_nonpos (sub_nonpos.mpr hh),abs_of_nonpos (sub_nonpos.mpr hk),neg_sub] using
    (le_div_iff₀ (by positivity : (0:ℝ) < k+1)).mp hep

theorem harmonic_difference_central (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, |2*(k:ℝ)-n| ≤ (n:ℝ)^(3/4:ℝ) →
      |(harmonic k:ℝ)-harmonic (n-k)| < ε := by
  have ht := central_width_ratio.eventually_lt_const (by linarith : (0:ℝ) < ε/4)
  filter_upwards [ht,center_contains 0,eventually_gt_atTop (0:ℕ)] with n hn hc hn0 k hk hw
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn0
  obtain ⟨_,_,h₁,h₂⟩ := hc k hk hw
  have hbound : |(harmonic k:ℝ)-harmonic (n-k)| * ((n:ℝ)/4) ≤ |(k:ℝ)-(n-k:ℕ)| := by
    by_cases hh : k ≤ n-k
    · exact (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)/4 ≤ k+1) (abs_nonneg _)).trans
        (harmonic_gap_central_bound k _ hh)
    · rw [abs_sub_comm (harmonic k:ℝ), abs_sub_comm (k:ℝ)]
      exact (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ)/4 ≤ (n-k:ℕ)+1) (abs_nonneg _)).trans
        (harmonic_gap_central_bound _ k (by omega))
  rw [Nat.cast_sub hk, show (k:ℝ)-((n:ℝ)-k) = 2*k-n by ring] at hbound
  have hh := (div_lt_iff₀ hnpos).mp hn
  nlinarith [mul_lt_mul_of_pos_right (le_trans hbound hw |>.trans_lt hh) (by norm_num : (0:ℝ)<4)]

theorem signedHarmonicPower_central (i : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, |2*(k:ℝ)-n| ≤ (n:ℝ)^(3/4:ℝ) →
      |(harmonicPower (i+1) k : ℝ) + (-1:ℝ)^(i+1)*(harmonicPower (i+1) (n-k):ℝ) -
        (if Even (i+1) then 2*∑' v : ℕ, 1/(v:ℝ)^(i+1) else 0)| < ε := by
  rcases i with _|i
  · simpa [harmonicPower,harmonic,reciprocalWeight,sub_eq_add_neg] using harmonic_difference_central ε hε
  let d := i+2
  let L := ∑' v : ℕ, 1/(v:ℝ)^d
  have hlim := harmonicPower_tendsto (show 1 < d by dsimp [d]; omega)
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hlim (ε/2) (by linarith)
  filter_upwards [center_contains M] with n hn k hk hw
  obtain ⟨h₁,h₂,_,_⟩ := hn k hk hw
  have h₁' := hM k h₁
  have h₂' := hM (n-k) h₂
  change |(harmonicPower d k : ℝ) + (-1:ℝ)^d*harmonicPower d (n-k) - (if Even d then 2*L else 0)| < ε
  change dist (harmonicPower d k : ℝ) L < ε/2 at h₁'
  change dist (harmonicPower d (n-k) : ℝ) L < ε/2 at h₂'
  rw [Real.dist_eq,abs_lt] at h₁' h₂'
  by_cases he : Even d
  · rw [if_pos he, he.neg_one_pow, one_mul,abs_lt]
    constructor <;> linarith
  · rw [if_neg he, (Nat.not_even_iff_odd.mp he).neg_one_pow, neg_one_mul, sub_zero,abs_lt]
    constructor <;> linarith

theorem signedHarmonicPower_growth (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      |(harmonicPower (i+1) k : ℝ) + (-1:ℝ)^(i+1)*(harmonicPower (i+1) (n-k):ℝ)| ≤
        C*(1+Real.log n)^d := by
  cases i with
  | zero =>
    refine ⟨2, by norm_num, 1, ?_⟩
    filter_upwards with n k hk
    have hb (t : ℕ) (ht : t ≤ n) : 0 ≤ (harmonic t : ℝ) ∧ (harmonic t : ℝ) ≤ 1+Real.log n := by
      refine ⟨?_, (show (harmonic t : ℝ) ≤ harmonic n by exact_mod_cast harmonic_mono ht).trans
        (harmonic_le_one_add_log _)⟩
      exact_mod_cast (show 0 ≤ harmonic t by simpa using harmonic_mono (Nat.zero_le t))
    have hh := hb k hk
    have hl := hb (n-k) (by omega)
    have he : |(harmonic k:ℝ)-harmonic (n-k)| ≤ 2*(1+Real.log n) := by
      rw [abs_le]; constructor <;> linarith
    simpa [harmonicPower,harmonic,reciprocalWeight,sub_eq_add_neg] using he
  | succ i =>
    let d := i+2
    let L := ∑' v : ℕ, 1/(v:ℝ)^d
    have hb := harmonicPower_bound (show 1 < d by dsimp [d]; omega)
    refine ⟨2*L, by have := hb 0; dsimp [L]; linarith, 0, ?_⟩
    filter_upwards with n k hk
    have h₁ := hb k
    have h₂ := hb (n-k)
    calc
      _ ≤ |(harmonicPower d k:ℝ)| + |(-1:ℝ)^d*(harmonicPower d (n-k):ℝ)| := abs_add_le ..
      _ ≤ 2*L*(1+Real.log n)^0 := by
        rw [abs_of_nonneg h₁.1,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg h₂.1]
        dsimp [L]
        linarith

end BinomialPowerSums.Companions
