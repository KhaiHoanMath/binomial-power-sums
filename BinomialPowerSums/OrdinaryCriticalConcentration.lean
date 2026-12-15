import BinomialPowerSums.EndpointMoments

/-!
# Endpoint concentration with a weight that may vanish at the maximum

We need consecutive *fixed shifts* of arbitrarily large even moments.
The symbol is allowed to change sign, but its most negative value must
have smaller magnitude than its positive maximum. The weight need only
be positive somewhere arbitrarily close to the maximum.
-/

namespace BinomialPowerSums.Moment

open Set MeasureTheory Filter Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]

omit [Measure.IsOpenPosMeasure μ] in
private theorem continuous_integrable {g : X → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem moment_lower (f w : X → ℝ) (hf : Continuous f) (hw : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x) (hf1 : ∀ x, f x ≤ 1)
    (hmax : ∀ d : ℝ, d < 1 → ∃ x, d < f x ∧ 0 < w x)
    (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, d^(2*n) * C ≤ ∫ x,w x * f x^(2*n) ∂μ := by
  let g (x) := max (f x - d) 0 * w x
  have hg : Continuous g := ((hf.sub continuous_const).max continuous_const).mul hw
  obtain ⟨x,hx,hx'⟩ := hmax d hd1
  have hm : 0 < max (f x - d) 0 := lt_max_of_lt_left (sub_pos.mpr hx)
  have hp : 0 < ∫ x,g x ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero hg (continuous_integrable μ hg)
      (fun x => mul_nonneg (le_max_right _ _) (hw0 x)) (mul_pos hm hx').ne'
  refine ⟨_,hp,fun n => ?_⟩
  rw [← integral_const_mul]
  apply integral_mono (continuous_integrable μ (continuous_const.mul hg))
    (continuous_integrable μ (hw.mul (hf.pow _)))
  intro x
  change _ * (max (f x-d) 0 * w x) ≤ _
  have hn : 0 ≤ f x ^ (2*n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  by_cases h : f x ≤ d
  · rw [max_eq_right (sub_nonpos.mpr h),zero_mul,mul_zero]
    exact mul_nonneg (hw0 x) hn
  rw [← mul_assoc,mul_comm _ (w x)]
  refine mul_le_mul_of_nonneg_left ?_ (hw0 x)
  exact (mul_le_of_le_one_right (pow_nonneg hd.le _)
    (max_le (by linarith [hf1 x]) zero_le_one)).trans
    (pow_le_pow_left₀ hd.le (le_of_not_ge h) _)

set_option maxHeartbeats 900000 in
theorem weighted_even_shift (f w : X → ℝ) (hf : Continuous f) (hw : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x) (hf1 : ∀ x, f x ≤ 1)
    (hmin : ∃ a : ℝ, a < 1 ∧ ∀ x, -a ≤ f x)
    (hmax : ∀ d : ℝ, d < 1 → ∃ x, d < f x ∧ 0 < w x) (j : ℕ) :
    let m (n : ℕ) := ∫ x, w x * f x^n ∂μ
    Tendsto (fun n : ℕ => m (2*n+j) / m (2*n)) atTop (𝓝 1) := by
  let g (n : ℕ) (x : X) := w x * f x^n
  let m (n : ℕ) := ∫ x,g n x ∂μ
  have hg (n : ℕ) : Integrable (g n) μ := continuous_integrable μ (hw.mul (hf.pow n))
  obtain ⟨a,ha,hmin⟩ := hmin
  have ha' (x) : |f x| ≤ 1 := abs_le.mpr ⟨(neg_le_neg ha.le).trans (hmin x),hf1 x⟩
  have hab (x) : |f x ^ j| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (ha' x)
  have hn (n : ℕ) (x) : 0 ≤ g (2*n) x := by
    unfold g
    rw [pow_mul]
    exact mul_nonneg (hw0 x) (pow_nonneg (sq_nonneg _) _)
  have he (n : ℕ) (x) : g (2*n) x - g (2*n+j) x = g (2*n) x * (1-f x^j) := by
    unfold g
    rw [pow_add]
    ring
  change Tendsto (fun n : ℕ => m (2*n+j) / m (2*n)) atTop (𝓝 1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun x : ℝ => x^j) 1 from (continuous_id.pow j).continuousAt)
    (ε/2) (half_pos hε)
  let c := max a (max (1-δ) 0)
  have hc : c < 1 := max_lt ha (max_lt (by linarith) zero_lt_one)
  have hc0 : 0 ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨d,hcd,hd⟩ := exists_between hc
  have hd0 := hc0.trans_lt hcd
  obtain ⟨C,hC,hl⟩ := moment_lower μ f w hf hw hw0 hf1 hmax d hd0 hd
  have hp (n : ℕ) : 0 < m (2*n) := (mul_pos (pow_pos hd0 _) hC).trans_le (hl n)
  have hlow (n : ℕ) : m (2*n+j) ≤ m (2*n) := by
    apply integral_mono (hg _) (hg _)
    intro x
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (hn n x) (sub_nonneg.mpr (le_of_abs_le (hab x)))
  let A := ∫ x,w x ∂μ
  have hA : 0 ≤ A := integral_nonneg hw0
  have hs (n : ℕ) :
      m (2*n) - m (2*n+j) ≤ ε/2 * m (2*n) + (2*c^(2*n))*A := by
    change (∫ x,g (2*n) x ∂μ) - (∫ x,g (2*n+j) x ∂μ) ≤
      ε/2 * (∫ x,g (2*n) x ∂μ) + (2*c^(2*n)) * ∫ x,w x ∂μ
    rw [← integral_sub (hg _) (hg _),← integral_const_mul,← integral_const_mul,
      ← integral_add ((hg _).const_mul _) ((continuous_integrable μ hw).const_mul _)]
    apply integral_mono ((hg _).sub (hg _))
      (((hg _).const_mul _).add ((continuous_integrable μ hw).const_mul _))
    intro x
    simp only [Pi.sub_apply, Pi.add_apply, he]
    by_cases h : c < f x
    · have hfx : dist (f x) 1 < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hf1 x))]
        have h1 : 1-δ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
        linarith
      have hl' : 1 - f x^j ≤ ε/2 := by
        have hb := hδ' hfx
        rw [Real.dist_eq,one_pow] at hb
        linarith [(abs_lt.mp hb).1]
      exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right hl' (hn n x)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (hw0 x))))
    · have hh : f x^(2*n) ≤ c^(2*n) :=
        (le_abs_self _).trans (by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
            ⟨(neg_le_neg (le_max_left _ _)).trans (hmin x), le_of_not_gt h⟩) _)
      apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hn n x))
      have hu : 1 - f x^j ≤ 2 := by linarith [(abs_le.mp (hab x)).1]
      apply (mul_le_mul_of_nonneg_left hu (hn n x)).trans
      change w x * _ * 2 ≤ _
      rw [mul_comm _ (2:ℝ),← mul_assoc, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (hw0 x)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hc0 hd0.le) ((div_lt_one hd0).mpr hcd)
  have ht : Tendsto (fun n : ℕ => (2*(c/d)^(2*n))*A / C) atTop (𝓝 0) := by
    have hco : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_mono
      (fun n => by change n ≤ 2*n; omega) tendsto_id
    simpa using (((hlim.comp hco).const_mul 2).mul_const A).div_const C
  filter_upwards [ht.eventually_lt_const (half_pos hε)] with n hn'
  have hsmall : (2*c^(2*n))*A/m (2*n) < ε/2 := by
    refine lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
      (mul_pos (pow_pos hd0 _) hC) (hl n)) ?_
    rw [div_pow] at hn'
    convert hn' using 1
    ring
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((div_le_one (hp n)).mpr (hlow n)))]
  have hh := div_le_div_of_nonneg_right (hs n) (hp n).le
  rw [sub_div, div_self (hp n).ne', add_div, mul_div_cancel_right₀ _ (hp n).ne'] at hh
  linarith

end
end BinomialPowerSums.Moment
