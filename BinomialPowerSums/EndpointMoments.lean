import BinomialPowerSums.DominantRoot
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The endpoint of a nonnegative moment sequence -/

namespace BinomialPowerSums.Moment

open Filter Topology MeasureTheory Set

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]

/-- The ratios of consecutive moments of a continuous nonnegative function on
a compact space converge to its maximum. In the normalized case, the
mass above any fixed threshold below one dominates the lower part
of the spectrum exponentially. -/
theorem normalized_moment_ratio (f : X → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) (hmax : ∃ x, f x = 1) :
    let m := fun n : ℕ ↦ ∫ x, f x^n ∂μ
    Tendsto (fun n ↦ m (n+1) / m n) atTop (𝓝 1) := by
  let m := fun n : ℕ ↦ ∫ x, f x^n ∂μ
  have hi (n : ℕ) : Integrable (fun x ↦ f x^n) μ :=
    (hf.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨x₀,hx₀⟩ := hmax
  have hp (n : ℕ) : 0 < m n := integral_pos_of_integrable_nonneg_nonzero (hf.pow n) (hi n)
    (fun x ↦ pow_nonneg (hf0 x) _) (x := x₀) (by simp [hx₀])
  have hanti (n : ℕ) : m (n+1) ≤ m n := by
    apply integral_mono (hi _) (hi _)
    intro x
    change f x^(n+1) ≤ f x^n
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (hf0 x) _) (hf1 x)
  change Tendsto (fun n ↦ m (n+1) / m n) atTop (𝓝 1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (ε/2) (1/2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/2 := min_le_right _ _
  have hdε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  let c := 1-δ
  let d := 1-δ/2
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hcd : c < d := by dsimp [c,d]; linarith
  let S := {x | d < f x}
  have hS : IsOpen S := isOpen_lt continuous_const hf
  have hS' : S.Nonempty := ⟨x₀, by change d < f x₀; rw [hx₀]; dsimp [d]; linarith⟩
  have hμS : 0 < μ.real S := lt_of_le_of_ne (by positivity)
    (Ne.symm <| ((measureReal_ne_zero_iff (μ := μ) (s := S) (by finiteness)).mpr (hS.measure_pos μ hS').ne'))
  have hlo (n : ℕ) : μ.real S * d^n ≤ m n := calc
    _ = ∫ _ in S, d^n ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in S, f x^n ∂μ := setIntegral_mono_on (integrable_const (d^n)).integrableOn (hi n).integrableOn
      hS.measurableSet (fun x hx ↦ pow_le_pow_left₀ hd0.le hx.le _)
    _ ≤ _ := setIntegral_le_integral (hi _) (ae_of_all _ fun x ↦ pow_nonneg (hf0 x) _)
  have herr (n : ℕ) : m n - m (n+1) ≤ δ*m n + c^n := by
    have H (x : X) : f x^n - f x^(n+1) ≤ δ * f x^n + c^n := by
      rw [pow_succ]
      by_cases h : f x ≤ c
      · nlinarith [pow_le_pow_left₀ (hf0 x) h n, mul_nonneg (pow_nonneg (hf0 x) n) (hf0 x),
          mul_nonneg hd.le (pow_nonneg (hf0 x) n)]
      · have : 1-δ ≤ f x := (le_of_not_ge h)
        nlinarith [mul_le_mul_of_nonneg_left this (pow_nonneg (hf0 x) n), pow_nonneg hc n]
    have H' := integral_mono ((hi n).sub (hi (n+1))) (((hi n).const_mul δ).add (integrable_const (c^n))) H
    simpa [m, integral_sub (hi n) (hi (n+1)), integral_add ((hi n).const_mul δ) (integrable_const (c^n)),
      integral_const_mul, Measure.real, measure_univ] using H'
  have hratio := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc hd0.le) ((div_lt_one hd0).mpr hcd)
  have hrat : Tendsto (fun n : ℕ ↦ (c/d)^n / μ.real S) atTop (𝓝 0) := by simpa using hratio.div_const (μ.real S)
  filter_upwards [hrat.eventually_lt_const (sub_pos.mpr hdε)] with n hn
  have he : c^n / m n ≤ (c/d)^n / μ.real S := calc
    _ ≤ c^n / (μ.real S * d^n) := div_le_div_of_nonneg_left (pow_nonneg hc _)
      (mul_pos hμS (pow_pos hd0 _)) (hlo n)
    _ = _ := by rw [div_pow]; ring
  have hy : (m n-m (n+1)) / m n ≤ (δ*m n+c^n)/m n :=
    div_le_div_of_nonneg_right (herr n) (hp n).le
  rw [sub_div, div_self (hp n).ne', add_div, mul_div_cancel_right₀ δ (hp n).ne'] at hy
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_one (hp n)).mpr (hanti n)))]
  linarith

end BinomialPowerSums.Moment
