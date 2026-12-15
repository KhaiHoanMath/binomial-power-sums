import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# A square-root combination near a positive endpoint

Let `A` and `B` be real power series converging absolutely at `1/R`,
with `A(0) ≠ 0`. For any `α > R > 0`, the function
`√t A(1/t) + B(1/t)` has a strict constant sign on some interval
immediately to the left of `α`. Indeed, its zeros give zeros of
`A(z)^2 - z B(z)^2` under inversion. The latter analytic function is
nonzero at the origin, so its zeros cannot accumulate at `1/α`.
-/

namespace BinomialPowerSums.SignedFreedom

open Filter Topology FormalMultilinearSeries Set
open scoped NNReal ENNReal

theorem analytic_inside {R x : ℝ} (hR : 0 < R) (a : ℕ → ℝ)
    (ha : Summable (fun n => |a n| / R^n)) (hx : 0 ≤ x) (hxr : x < R⁻¹) :
    AnalyticAt ℝ (ofScalarsSum a) x := by
  have hr : ENNReal.ofNNReal ⟨R⁻¹,inv_nonneg.mpr hR.le⟩ ≤ (ofScalars ℝ a).radius := by
    apply le_radius_of_summable_norm
    change Summable (fun n => ‖ofScalars ℝ a n‖ * (R⁻¹)^n)
    simpa only [ofScalars_norm, Real.norm_eq_abs, inv_pow, div_eq_mul_inv] using ha
  apply (ofScalars ℝ a).analyticOnNhd
  apply Metric.eball_subset_eball hr
  erw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx]
  exact hxr

theorem eval_inv (a : ℕ → ℝ) (t : ℝ) :
    ofScalarsSum a t⁻¹ = ∑' n, a n / t^n := by
  simp only [ofScalars_sum_eq, smul_eq_mul, inv_pow, div_eq_mul_inv]

/-- A reciprocal power series is continuous to the right of the
growth bound for its coefficients. -/
theorem continuous_sum {R : ℝ} (hR : 0 < R) (a : ℕ → ℝ)
    (ha : Summable (fun n => |a n| / R^n)) :
    ContinuousOn (fun t : ℝ => ∑' n, a n / t^n) (Ioi R) := by
  simp_rw [← eval_inv]
  intro t ht
  have ht0 := hR.trans (mem_Ioi.mp ht)
  have hA := analytic_inside hR a ha (inv_nonneg.mpr ht0.le) ((inv_lt_inv₀ ht0 hR).mpr ht)
  exact (hA.continuousAt.comp (continuousAt_inv₀ ht0.ne')).continuousWithinAt

private theorem nonvanishing_on_left {R α : ℝ} (hR : 0 < R) (hα : R < α)
    (a b : ℕ → ℝ) (ha : Summable (fun n => |a n| / R^n))
    (hb : Summable (fun n => |b n| / R^n)) (ha0 : a 0 ≠ 0) :
    ∀ᶠ t in 𝓝[<] α, Real.sqrt t * (∑' n, a n / t^n) + (∑' n, b n / t^n) ≠ 0 := by
  have hα0 := hR.trans hα
  have hinv : 0 < α⁻¹ := inv_pos.mpr hα0
  have hlt : α⁻¹ < R⁻¹ := (inv_lt_inv₀ hα0 hR).mpr hα
  let f : ℝ → ℝ := fun z => (ofScalarsSum a z)^2 - z*(ofScalarsSum b z)^2
  have hf : AnalyticOnNhd ℝ f (Icc 0 α⁻¹) := by
    intro x hx
    have hxr := hx.2.trans_lt hlt
    exact ((analytic_inside hR a ha hx.1 hxr).pow 2).sub
      (analyticAt_id.mul ((analytic_inside hR b hb hx.1 hxr).pow 2))
  have hzero : f 0 ≠ 0 := by simp [f, ha0]
  have he : ∀ᶠ z in 𝓝[≠] α⁻¹, f z ≠ 0 := by
    apply (hf _ (right_mem_Icc.mpr hinv.le)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro h
    exact hzero (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc
      (right_mem_Icc.mpr hinv.le) h (left_mem_Icc.mpr hinv.le))
  rw [eventually_nhdsWithin_iff] at he ⊢
  filter_upwards [(continuousAt_inv₀ hα0.ne').eventually he, eventually_gt_nhds hα0]
    with t ht ht0 htα
  intro h
  apply ht (inv_injective.ne (ne_of_lt (mem_Iio.mp htα)))
  simp only [f, eval_inv]
  have hsq := congrArg (fun y : ℝ => y^2) (eq_neg_of_add_eq_zero_left h)
  rw [mul_pow, Real.sq_sqrt ht0.le, neg_sq] at hsq
  rw [← hsq, inv_mul_cancel_left₀ ht0.ne', sub_self]

/-- A continuous weight that is nonzero just below an endpoint has a
strict constant sign on a sufficiently short interval. -/
theorem sign_of_eventually_ne {R α : ℝ} (hα : R < α)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Ioi R)) (hn : ∀ᶠ t in 𝓝[<] α, g t ≠ 0) :
    ∃ c : ℝ, R < c ∧ c < α ∧ ∃ ε : ℝ, |ε| = 1 ∧ ∀ t : ℝ, c < t → t < α →
      0 < ε * g t := by
  obtain ⟨d, hd, hdg⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hn
  obtain ⟨c, hc, hcα⟩ := exists_between (max_lt hα (mem_Iio.mp hd))
  obtain ⟨x, hx, hxα⟩ := exists_between hcα
  have hRc := (le_max_left _ _).trans_lt hc
  have hne (t : ℝ) (ht : t ∈ Ioo c α) : g t ≠ 0 :=
    hdg ⟨(le_max_right _ _).trans_lt (hc.trans ht.1), ht.2⟩
  have hg : ContinuousOn g (Ioo c α) := hg.mono (fun _ ht => hRc.trans ht.1)
  have hxI : x ∈ Ioo c α := ⟨hx,hxα⟩
  refine ⟨c,hRc,hcα,?_⟩
  rcases lt_or_gt_of_ne (hne x hxI) with hneg | hpos
  · refine ⟨-1,by simp,fun t ht htα => ?_⟩
    rw [neg_one_mul, neg_pos]
    by_contra! h
    obtain ⟨y, hy, hy0⟩ := isPreconnected_Ioo.intermediate_value hxI ⟨ht,htα⟩ hg ⟨hneg.le,h⟩
    exact hne y hy hy0
  · refine ⟨1,by simp,fun t ht htα => ?_⟩
    rw [one_mul]
    by_contra! h
    obtain ⟨y, hy, hy0⟩ := isPreconnected_Ioo.intermediate_value ⟨ht,htα⟩ hxI hg ⟨h,hpos.le⟩
    exact hne y hy hy0

/-- The leading square-root term cannot be cancelled on any interval
at the endpoint by a series with the same absolute convergence bound. -/
theorem endpoint_sign {R α : ℝ} (hR : 0 < R) (hα : R < α)
    (a b : ℕ → ℝ) (ha : Summable (fun n => |a n| / R^n))
    (hb : Summable (fun n => |b n| / R^n)) (ha0 : a 0 ≠ 0) :
    ∃ c : ℝ, R < c ∧ c < α ∧ ∃ ε : ℝ, |ε| = 1 ∧ ∀ t : ℝ, c < t → t < α →
      0 < ε * (Real.sqrt t * (∑' n, a n / t^n) + (∑' n, b n / t^n)) := by
  let g : ℝ → ℝ := fun t => Real.sqrt t * (∑' n, a n / t^n) + (∑' n, b n / t^n)
  have hn : ∀ᶠ t in 𝓝[<] α, g t ≠ 0 := nonvanishing_on_left hR hα a b ha hb ha0
  exact sign_of_eventually_ne hα g ((Real.continuous_sqrt.continuousOn.mul
    (continuous_sum hR a ha)).add (continuous_sum hR b hb)) hn

end BinomialPowerSums.SignedFreedom
