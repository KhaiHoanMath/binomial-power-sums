import BinomialPowerSums.WeightedHarmonicGap
import BinomialPowerSums.WeightedHarmonicSquare
import BinomialPowerSums.FourthCoefficient

/-! # Higher moments of the harmonic gap in ordinary binomial rows -/

namespace BinomialPowerSums.Companions

open Finset Filter Topology

noncomputable section

/-- Normalized expectation under a positive binomial power row of exponent `s+1`. -/
def ordinaryMean (s n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range (n+1), (n.choose k : ℝ)^(s+1)*f k)/(ordinary (s+1) n : ℝ)

theorem ordinaryMean_add (s n : ℕ) (f g : ℕ → ℝ) :
    ordinaryMean s n (fun k => f k+g k) = ordinaryMean s n f + ordinaryMean s n g := by
  simp [ordinaryMean,mul_add,sum_add_distrib,add_div]

theorem ordinaryMean_mul (s n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    ordinaryMean s n (fun k => c*f k) = c*ordinaryMean s n f := by
  simp only [ordinaryMean, mul_left_comm _ c, ← mul_sum, mul_div_assoc]

theorem ordinaryMean_mono (s n : ℕ) {f g : ℕ → ℝ} (h : ∀ k ≤ n, f k ≤ g k) :
    ordinaryMean s n f ≤ ordinaryMean s n g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (h k (mem_range_succ_iff.mp hk)) (by positivity))

theorem ordinaryMean_const (s n : ℕ) (c : ℝ) : ordinaryMean s n (fun _ => c) = c := by
  rw [ordinaryMean,← sum_mul]
  have hp : (ordinary (s+1) n : ℝ) ≠ 0 := by exact_mod_cast (ordinary_pos _ _).ne'
  simp [ordinary] at hp ⊢
  field_simp

private theorem harmonic_mono' : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

private theorem log_poly_over_index (d : ℕ) :
    Tendsto (fun n : ℕ => (1+Real.log n)^d/(n : ℝ)) atTop (𝓝 0) := by
  let t (i n : ℕ) := Real.log (n:ℝ)^i/(n:ℝ)*(d.choose i : ℝ)
  have h (i : ℕ) : Tendsto (t i) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 i one_ne_zero).comp tendsto_natCast_atTop_atTop
    simpa [t,Function.comp_def] using h0.mul_const (d.choose i : ℝ)
  have hh := tendsto_finsetSum (s:=range (d+1)) (fun i _ => h i)
  simpa only [sum_const_zero] using hh.congr (by
    intro n
    change (∑ i ∈ range (d+1), t i n) = (1+Real.log n)^d/n
    rw [add_comm 1,add_pow,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    simp [t]
    ring)

private theorem harmonic_abs_bound (n k : ℕ) (hk : k ≤ n) :
    |(harmonic k : ℝ) - harmonic (n-k)| ≤ 1+Real.log n := by
  have h1 (j : ℕ) (hj : j≤n) : (harmonic j : ℝ) ≤ 1+Real.log n := by
    exact le_trans (by exact_mod_cast harmonic_mono' hj) (harmonic_le_one_add_log n)
  have h0 (j : ℕ) : 0 ≤ (harmonic j : ℝ) := by
    exact_mod_cast (show 0≤harmonic j by simpa using harmonic_mono' (Nat.zero_le j))
  exact abs_le.mpr ⟨by linarith [h1 (n-k) (Nat.sub_le n k),h0 k],by linarith [h1 k hk,h0 (n-k)]⟩

/-- Every absolute harmonic-gap moment of order at least two tends to zero. -/
theorem ordinary_weighted_harmonicGap_pow_tendsto (s j : ℕ) :
    Tendsto (fun n => ordinaryMean s n (fun k => |(harmonic k : ℝ)-harmonic (n-k)|^(j+2))) atTop (𝓝 0) := by
  have hh := (log_poly_over_index (j+2)).const_mul 16
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hh)
  · filter_upwards with n
    dsimp [ordinaryMean]
    positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hlog : 0 ≤ (1+Real.log (n:ℝ)) := by
      have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.log_nonneg h1]
    calc
      _ ≤ ordinaryMean s n (fun k => (1+Real.log n)^j*((harmonic k : ℝ)-harmonic (n-k))^2) := by
        apply ordinaryMean_mono
        intro k hk
        rw [pow_add,sq_abs]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (harmonic_abs_bound n k hk) j) (sq_nonneg _)
      _ = _ := ordinaryMean_mul s n _ _
      _ ≤ (1+Real.log n)^j*(16*(1+Real.log n)^2/n) :=
        mul_le_mul_of_nonneg_left (ordinary_weighted_harmonicGap_bound s n hn) (pow_nonneg hlog j)
      _ = _ := by rw [pow_add]; ring

private theorem harmonic_cube_comparison (k l : ℕ) :
    0 ≤ ((harmonic k:ℝ)-harmonic l)*((harmonicPower 3 k:ℝ)-harmonicPower 3 l) ∧
    ((harmonic k:ℝ)-harmonic l)*((harmonicPower 3 k:ℝ)-harmonicPower 3 l) ≤ ((harmonic k:ℝ)-harmonic l)^2 := by
  have mono3 : Monotone (harmonicPower 3) := by
    apply monotone_nat_of_le_succ
    intro n
    simp [harmonicPower,sum_range_succ,reciprocalWeight]
    positivity
  have monoD : Monotone (fun n => harmonic n - harmonicPower 3 n) := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [harmonic_succ,harmonicPower,sum_range_succ]
    have h0 : (0:ℚ) ≤ reciprocalWeight n := by dsimp [reciprocalWeight]; positivity
    have h1 : reciprocalWeight n ≤ 1 := by dsimp [reciprocalWeight]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
    change harmonic n - _ ≤ harmonic n + reciprocalWeight n - _
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (by linarith : 0 ≤ 1+reciprocalWeight n)]
  have he (i j : ℕ) (h : i≤j) :
      0 ≤ (harmonicPower 3 j : ℝ)-harmonicPower 3 i ∧
      (harmonicPower 3 j : ℝ)-harmonicPower 3 i ≤ (harmonic j : ℝ)-harmonic i := by
    constructor
    · exact sub_nonneg.mpr (by exact_mod_cast mono3 h)
    · have H := monoD h
      change harmonic i - harmonicPower 3 i ≤ harmonic j - harmonicPower 3 j at H
      exact_mod_cast (show harmonicPower 3 j-harmonicPower 3 i ≤ harmonic j-harmonic i by linarith)
  rcases le_total l k with H|H
  · obtain ⟨h0,h1⟩ := he l k H
    exact ⟨mul_nonneg (h0.trans h1) h0, by simpa [sq] using mul_le_mul_of_nonneg_left h1 (h0.trans h1)⟩
  · obtain ⟨h0,h1⟩ := he k l H
    constructor
    · nlinarith [mul_nonneg (h0.trans h1) h0]
    · nlinarith [mul_le_mul_of_nonneg_left h1 (h0.trans h1)]

/-- The mixed first and third harmonic gaps make no limiting contribution. -/
theorem ordinary_weighted_harmonicGap_cube_tendsto (s : ℕ) :
    Tendsto (fun n => ordinaryMean s n (fun k => ((harmonic k:ℝ)-harmonic (n-k))*
      ((harmonicPower 3 k:ℝ)-harmonicPower 3 (n-k)))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ordinary_weighted_harmonicGap_tendsto s)
  · filter_upwards with n
    rw [← ordinaryMean_const s n 0]
    exact ordinaryMean_mono s n (fun k _ => (harmonic_cube_comparison k (n-k)).1)
  · filter_upwards with n
    exact ordinaryMean_mono s n (fun k _ => (harmonic_cube_comparison k (n-k)).2)

/-- The mixed first and second harmonic moments make no limiting contribution. -/
theorem ordinary_weighted_harmonicGap_square_mixed_tendsto (s : ℕ) :
    Tendsto (fun n => ordinaryMean s n (fun k => ((harmonic k:ℝ)-harmonic (n-k))^2*
      ((harmonicSquare k:ℝ)+harmonicSquare (n-k)))) atTop (𝓝 0) := by
  have hb (k : ℕ) : 0 ≤ (harmonicSquare k : ℝ) ∧ (harmonicSquare k : ℝ) ≤ Real.pi^2/6 := by
    constructor
    · simp [harmonicSquare,reciprocalWeight]; positivity
    · apply ge_of_tendsto harmonicSquare_tendsto
      filter_upwards [eventually_ge_atTop k] with j hj
      simp only [harmonicSquare,Rat.cast_sum,Rat.cast_pow]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun m _ _ => sq_nonneg _)
  have ht := (ordinary_weighted_harmonicGap_tendsto s).const_mul (Real.pi^2/3)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero] using ht)
  · filter_upwards with n
    rw [← ordinaryMean_const s n 0]
    exact ordinaryMean_mono s n (fun k _ => mul_nonneg (sq_nonneg _) (add_nonneg (hb _).1 (hb _).1))
  · filter_upwards with n
    change _ ≤ _*ordinaryMean _ _ _
    rw [← ordinaryMean_mul]
    apply ordinaryMean_mono
    intro k _
    rw [mul_comm (Real.pi^2/3)]
    exact mul_le_mul_of_nonneg_left (by linarith [(hb k).2,(hb (n-k)).2]) (sq_nonneg _)

end

end BinomialPowerSums.Companions
