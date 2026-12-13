import BinomialPowerSums.PrimeJetLogarithm
import BinomialPowerSums.PrimeJetDixonBoundary

/-! # The Dixon cubic logarithmic derivative is transcendental

The derivative of the normalized series is comparable to the geometric
series. The quotient by the derivative with its singular factor removed
therefore has slow unbounded growth.
-/

namespace BinomialPowerSums.PrimeJet.Dixon

open Filter Topology PowerSeries
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

def cubic : ℂ⟦X⟧ := mk fun n ↦ (alternating 3 n : ℂ)

def regularized : ℂ⟦X⟧ := (1 - 27 * X) * derivative ℂ cubic

private def weighted (n : ℕ) := 27 * ((n:ℝ)+1) * normalized (n+1)

private theorem weight_bounds (n : ℕ) : 1 ≤ weighted n ∧ weighted n ≤ 27 := by
  have h : 0 ≤ 27*((n:ℝ)+1) := by positivity
  unfold weighted
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left (dixon_bounds (n+1)).1 h)
    push_cast
    field_simp
    linarith
  · apply le_trans (mul_le_mul_of_nonneg_left (dixon_bounds (n+1)).2 h)
    push_cast
    field_simp
    linarith

def v (t : ℝ) : ℝ := (1 - radius t) * ∑' n, weighted n * radius t^n

theorem estimate_v : ∀ᶠ t in atTop, 1 ≤ v t ∧ v t ≤ 27 ∧
    Value ((radius t:ℂ)/27) regularized (v t : ℂ) := by
  filter_upwards [radius_limit.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht
  have hp : 0 < radius t := ht
  have hu : radius t < 1 := by unfold radius; linarith [Real.exp_pos (-t)]
  have hm : 0 < 1 - radius t := sub_pos.mpr hu
  have hs := hasSum_geometric_of_lt_one hp.le hu
  have hl (n : ℕ) : radius t^n ≤ weighted n * radius t^n :=
    le_mul_of_one_le_left (pow_pos hp n).le (weight_bounds n).1
  have hh (n : ℕ) : weighted n * radius t^n ≤ 27 * radius t^n :=
    mul_le_mul_of_nonneg_right (weight_bounds n).2 (pow_pos hp n).le
  have hw := ((hs.mul_left 27).summable.of_nonneg_of_le
    (fun n ↦ (pow_pos hp n).le.trans (hl n)) hh).hasSum
  refine ⟨?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left (hasSum_le hl hs hw) hm.le
    rwa [mul_inv_cancel₀ hm.ne'] at h
  · have h := mul_le_mul_of_nonneg_left (hasSum_le hh hw (hs.mul_left 27)) hm.le
    rwa [mul_left_comm, mul_inv_cancel₀ hm.ne', mul_one] at h
  · have hder : Value ((radius t:ℂ)/27) (derivative ℂ cubic)
        ((∑' n, weighted n * radius t^n : ℝ) : ℂ) := by
      unfold Value
      convert! Complex.ofRealCLM.hasSum hw using 1
      ext n
      change _ = ((weighted n * radius t^n : ℝ) : ℂ)
      simp [coeff_derivative, cubic, weighted, normalized, pow_succ, div_pow]
      ring
    have hpoly := value_polynomial ((radius t:ℂ)/27)
      (1 - 27 * Polynomial.X : Polynomial ℂ)
    have hpw : (↑(1 - 27 * Polynomial.X : Polynomial ℂ) : ℂ⟦X⟧) = 1 - 27 * X := by
      rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_X]
      exact congrArg (fun c : ℂ⟦X⟧ ↦ 1 - c*X)
        (map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) 27)
    rw [hpw] at hpoly
    have he := hpoly.mul hder
    have hh' : Polynomial.eval ((radius t:ℂ)/27) (1 - 27 * Polynomial.X) =
        ((1-radius t : ℝ) : ℂ) := by simp; ring
    rw [hh', ← Complex.ofReal_mul] at he
    exact he

theorem regularized_ne_zero : (regularized : LaurentSeries ℂ) ≠ 0 := by
  apply (map_ne_zero_iff _ (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))).mpr
  intro h
  have he := congrArg (coeff 0) h
  norm_num [regularized, sub_mul, mul_assoc, coeff_derivative, cubic] at he
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative] at he
  have h := alternating_three_pos 1
  norm_num at he
  omega

theorem cubic_quotient_transcendental :
    Transcendental (RatFunc ℂ) ((cubic : LaurentSeries ℂ) / (regularized : LaurentSeries ℂ)) := by
  apply quotient_slow_transcendental cubic regularized (fun t ↦ (radius t : ℂ)/27)
    (fun t ↦ (radial t : ℂ)) (fun t ↦ (v t : ℂ)) (1/27) regularized_ne_zero
  · filter_upwards [radial_estimate] with t ht
    simpa [cubic] using ht.1
  · filter_upwards [estimate_v] with t ht
    exact ht.2.2
  · simpa using radius_limit.ofReal.div_const 27
  · filter_upwards [estimate_v, radial_limit.eventually (eventually_gt_atTop 0)] with t ht hy
    exact ⟨Complex.ofReal_ne_zero.mpr (ne_of_gt hy),
      Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le ht.1))⟩
  · have hv : Tendsto (fun t ↦ v t / radial t) atTop (𝓝 0) := by
      have h27 : Tendsto (fun t ↦ (27:ℝ) / radial t) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using radial_limit.inv_tendsto_atTop.const_mul 27
      apply squeeze_zero' _ _ h27
      · filter_upwards [estimate_v,radial_limit.eventually (eventually_gt_atTop 0)] with t ht hy
        exact div_nonneg (zero_le_one.trans ht.1) hy.le
      · filter_upwards [estimate_v,radial_limit.eventually (eventually_gt_atTop 0)] with t ht hy
        exact div_le_div_of_nonneg_right ht.2.1 hy.le
    simpa using hv.ofReal
  · intro i
    have hv : Tendsto (fun t ↦ Real.exp (-t) * (radial t / v t)^i) atTop (𝓝 0) := by
      apply squeeze_zero' _ _ (radial_slow i)
      · filter_upwards [estimate_v,radial_limit.eventually (eventually_gt_atTop 0)] with t ht hy
        exact mul_nonneg (Real.exp_pos _).le (pow_nonneg
          (div_nonneg hy.le (zero_le_one.trans ht.1)) _)
      · filter_upwards [estimate_v,radial_limit.eventually (eventually_gt_atTop 0)] with t ht hy
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (div_nonneg hy.le (zero_le_one.trans ht.1)) (div_le_self hy.le ht.1) i) (Real.exp_pos _).le
    have hh := hv.ofReal.mul_const (-(1:ℂ)/27)
    rw [Complex.ofReal_zero, zero_mul] at hh
    apply hh.congr
    intro t
    unfold radius
    push_cast
    ring

/-- Removing the regularizing polynomial gives transcendence of the
logarithmic derivative itself. -/
theorem cubic_logarithmic_derivative_transcendental :
    Transcendental (RatFunc ℂ)
      ((derivative ℂ cubic : LaurentSeries ℂ) / (cubic : LaurentSeries ℂ)) := by
  let ι := algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)
  let φ := algebraMap (RatFunc ℂ) (LaurentSeries ℂ)
  let p : Polynomial ℂ := 1 - 27 * Polynomial.X
  have hp : (p : ℂ⟦X⟧) = 1 - 27 * X := by
    rw [show p = 1 - 27 * Polynomial.X from rfl, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_X]
    exact congrArg (fun c : ℂ⟦X⟧ ↦ 1 - c*X)
      (map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) 27)
  have he : φ (p : RatFunc ℂ) = ι (1 - 27 * X) := by
    rw [← hp]
    exact (RatFunc.coe_coe p).symm
  intro h
  apply cubic_quotient_transcendental
  change IsAlgebraic (RatFunc ℂ) (ι cubic / ι regularized)
  rw [regularized, map_mul, ← he, ← inv_div, mul_div_assoc]
  exact ((isAlgebraic_algebraMap (A := LaurentSeries ℂ) (p : RatFunc ℂ)).mul h).inv

end
end BinomialPowerSums.PrimeJet.Dixon
