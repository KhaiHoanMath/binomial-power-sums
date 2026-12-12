import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Vertical contour shift for the negative-row integral

Apply Cauchy–Goursat to a rectangle of height `2T` and let `T` tend to
infinity. The hypotheses on the horizontal edges are only needed for
large `T`, uniformly across the width of the strip.
-/

namespace BinomialPowerSums.NegativeKernel

open Complex Filter MeasureTheory
open scoped Topology

private theorem horizontal_limit {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ → ℂ)
    (hg : ∀ᶠ t : ℝ in atTop, ∀ x ∈ Set.Icc a b, ‖g t x‖ ≤ 1/t^2) :
    Tendsto (fun t ↦ ∫ x in a..b, g t x) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ 1/t^2 * |b - a|) atTop (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [inv_pow, one_div, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul] using
      (hi.pow 2).mul_const |b - a|
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hg] with t ht
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hab] at hx
  exact ht x ⟨hx.1.le, hx.2⟩

/-- Equality of the vertical integrals of a holomorphic integrand on a
closed strip with integrable sides and uniform quadratic decay. -/
theorem shift_strip (f : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ z : ℂ, z.re ∈ Set.Icc a b → DifferentiableAt ℂ f z)
    (ha : Integrable (fun y : ℝ ↦ f (a + y * Complex.I)))
    (hb : Integrable (fun y : ℝ ↦ f (b + y * Complex.I)))
    (hdec : ∀ᶠ y : ℝ in Filter.atTop, ∀ x ∈ Set.Icc a b,
      ‖f ((x:ℂ) + y * Complex.I)‖ ≤ 1/y^2 ∧ ‖f ((x:ℂ) - y * Complex.I)‖ ≤ 1/y^2) :
    (∫ y : ℝ, f (a + y * Complex.I)) = ∫ y : ℝ, f (b + y * Complex.I) := by
  have top := horizontal_limit hab (fun t x ↦ f ((x:ℂ) + t * I))
    (hdec.mono fun _ ht x hx ↦ (ht x hx).1)
  have bot := horizontal_limit hab (fun t x ↦ f ((x:ℂ) - t * I))
    (hdec.mono fun _ ht x hx ↦ (ht x hx).2)
  have left := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have right := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have total := ((bot.sub top).add (right.const_mul I)).sub (left.const_mul I)
  have lim := tendsto_nhds_unique total (b := 0) (by
    refine tendsto_const_nhds.congr (fun t ↦ ?_)
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ⟨a,-t⟩ ⟨b,t⟩ (by
        intro z hz
        have hx : z.re ∈ Set.uIcc a b := hz.1
        rw [Set.uIcc_of_le hab] at hx
        exact (hd z hx).differentiableWithinAt)
    simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg, smul_eq_mul, id_eq] using h.symm)
  rw [sub_self, zero_add, sub_eq_zero] at lim
  exact (mul_left_cancel₀ I_ne_zero lim).symm

end BinomialPowerSums.NegativeKernel
