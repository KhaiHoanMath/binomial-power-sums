import BinomialPowerSums.SignedFreedomMoment
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# A logarithmic moment at a positive endpoint

If a reciprocal series cancels a nontrivial weighted series with weight
`t log t` throughout an interval, analytic continuation forces
`A(z) log z = z B(z)` for small positive `z`. This contradicts the
nonvanishing of `A(0)`. The same argument excludes accumulating zeros,
giving a uniform choice of sign in the moment estimate.
-/

namespace BinomialPowerSums.SignedFreedom

open Filter Topology FormalMultilinearSeries Set PowerSeries
open scoped PowerSeries

theorem continuous_log_mul_self : Continuous (fun t : ℝ => Real.log t * t) := by
  simpa only [mul_comm] using Real.continuous_mul_log

private theorem log_nonvanishing {R α : ℝ} (hR : 0 < R) (hα : R < α)
    (a b : ℕ → ℝ) (ha : Summable (fun n => |a n| / R^n))
    (hb : Summable (fun n => |b n| / R^n)) (ha0 : a 0 ≠ 0) :
    ∀ᶠ t in 𝓝[<] α, Real.log t * t * (∑' n, a n / t^n) + (∑' n, b n / t^n) ≠ 0 := by
  have hα0 := hR.trans hα
  have hR' : 0 < R⁻¹ := inv_pos.mpr hR
  have hinv : α⁻¹ ∈ Ioo 0 R⁻¹ := ⟨inv_pos.mpr hα0, (inv_lt_inv₀ hα0 hR).mpr hα⟩
  let f : ℝ → ℝ := fun z => Real.log z * ofScalarsSum a z - z * ofScalarsSum b z
  have hf : AnalyticOnNhd ℝ f (Ioo 0 R⁻¹) := by
    intro x hx
    exact ((analyticAt_log hx.1).mul (analytic_inside hR a ha hx.1.le hx.2)).sub
      (analyticAt_id.mul (analytic_inside hR b hb hx.1.le hx.2))
  have he : ∀ᶠ z in 𝓝[≠] α⁻¹, f z ≠ 0 := by
    apply (hf _ hinv).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro h
    have hzero := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hinv h
    have hA := (analytic_inside hR a ha le_rfl hR').continuousAt
    have hB := (analytic_inside hR b hb le_rfl hR').continuousAt
    have hA₀ : ofScalarsSum a (0:ℝ) ≠ 0 := by simpa using ha0
    have hq : ContinuousAt (fun z : ℝ => z * ofScalarsSum b z / ofScalarsSum a z) 0 :=
      (continuousAt_id.mul hB).div hA hA₀
    have hlow : ∀ᶠ z in 𝓝[>] (0:ℝ), -1 < z * ofScalarsSum b z / ofScalarsSum a z :=
      hq.continuousWithinAt.eventually (eventually_gt_nhds (by simp))
    have hfalse : ∀ᶠ _z in 𝓝[>] (0:ℝ), False := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hR').filter_mono nhdsWithin_le_nhds,
        (hA.eventually_ne hA₀).filter_mono nhdsWithin_le_nhds, hlow,
        Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-1))]
        with z hz hzR hzA hl hh
      have hval : Real.log z = z * ofScalarsSum b z / ofScalarsSum a z :=
        (eq_div_iff hzA).mpr (sub_eq_zero.mp (hzero ⟨hz,hzR⟩))
      exact hl.not_ge (hval.symm.le.trans hh.le)
    exact hfalse.exists.choose_spec
  rw [eventually_nhdsWithin_iff] at he ⊢
  filter_upwards [(continuousAt_inv₀ hα0.ne').eventually he, eventually_gt_nhds hα0]
    with t ht ht0 htα
  intro h
  apply ht (inv_injective.ne (ne_of_lt (mem_Iio.mp htα)))
  simp only [f, eval_inv, Real.log_inv]
  have hval := eq_neg_of_add_eq_zero_right h
  rw [hval]
  field_simp
  ring

/-- The weighted combination has one strict sign immediately below `α`. -/
theorem log_endpoint_sign {R α : ℝ} (hR : 0 < R) (hα : R < α)
    (a b : ℕ → ℝ) (ha : Summable (fun n => |a n| / R^n))
    (hb : Summable (fun n => |b n| / R^n)) (ha0 : a 0 ≠ 0) :
    ∃ c : ℝ, R < c ∧ c < α ∧ ∃ ε : ℝ, |ε| = 1 ∧ ∀ t : ℝ, c < t → t < α →
      0 < ε * (Real.log t * t * (∑' n, a n / t^n) + (∑' n, b n / t^n)) := by
  exact sign_of_eventually_ne hα _ ((continuous_log_mul_self.continuousOn.mul
    (continuous_sum hR a ha)).add (continuous_sum hR b hb))
    (log_nonvanishing hR hα a b ha hb ha0)

/-- The logarithmic moment cannot be cancelled by ordinary moments. -/
theorem log_moment_obstruction {d : ℕ} {S : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
    {R α : ℝ} {A B : ℝ⟦X⟧} (hS : IsCompact S) (hf : Continuous f)
    (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ α)
    (hpt : ∀ t : ℝ, 0 < t → t < α → ∃ x ∈ interior S, f x = t)
    (hR : 0 < R) (hRα : R < α)
    (ha : Converges R A) (hb : Converges R B) (ha0 : coeff 0 A ≠ 0) :
    ¬ Converges R (A * moment S f (fun t => Real.log t * t) + B * moment S f (fun _ => 1)) := by
  exact weighted_moment_obstruction continuous_log_mul_self hS hf hlo hhi hpt hR hRα ha hb
    (log_endpoint_sign hR hRα (fun n => coeff n A) (fun n => coeff n B) ha hb ha0)

end BinomialPowerSums.SignedFreedom
