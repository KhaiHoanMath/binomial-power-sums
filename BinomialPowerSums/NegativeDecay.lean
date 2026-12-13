import BinomialPowerSums.NegativeKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Decay on horizontal edges and integrability on vertical lines

When the sine exponent is strictly larger than the cosine exponent,
one exponential factor remains in the denominator. It dominates every
polynomial, uniformly as the real coordinate varies in a bounded strip.
The same bound on both tails gives absolute integrability on any
vertical line avoiding the poles.
-/

namespace BinomialPowerSums.NegativeKernel

open Polynomial Filter MeasureTheory
open scoped Real

/-- A polynomial growth bound adapted to the two horizontal edges of
a rectangle. Only a bound on the modulus of the input is needed. -/
private theorem polynomial_growth (P : ℚ[X]) :
    ∃ (K : ℝ) (d : ℕ), 0 ≤ K ∧
      ∀ y : ℝ, 1 ≤ y → ∀ z : ℂ, ‖z‖ ≤ 2*y → ‖aeval z P‖ ≤ K * y^d := by
  induction P using Polynomial.induction_on with
  | C a =>
    exact ⟨‖algebraMap ℚ ℂ a‖, 0, norm_nonneg _, fun y _ z _ ↦
      by rw [aeval_C, pow_zero, mul_one]⟩
  | add P Q hp hq =>
    obtain ⟨A, i, ha, hp⟩ := hp
    obtain ⟨B, j, hb, hq⟩ := hq
    refine ⟨A+B, i+j, add_nonneg ha hb, ?_⟩
    intro y hy z hz
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((hp y hy z hz).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hy (Nat.le_add_right i j)) ha))
      ((hq y hy z hz).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hy (Nat.le_add_left j i)) hb)))
  | monomial n a ih =>
    obtain ⟨K, i, hk, hi⟩ := ih
    refine ⟨K*2, i+1, by positivity, ?_⟩
    intro y hy z hz
    have hy0 : 0 ≤ y := zero_le_one.trans hy
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, norm_mul]
    exact (mul_le_mul (hi y hy z hz) hz (norm_nonneg _) (by positivity)).trans_eq
      (by rw [pow_succ]; ring)

/-- Exponential estimates with constants independent of the real part. -/
private theorem trig_bounds (z : ℂ) (hz : 1 ≤ |z.im|) :
    ‖Complex.cos z‖ ≤ Real.exp |z.im| ∧
      Real.exp |z.im| / 4 ≤ ‖Complex.sin z‖ := by
  have h₁ : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]
    simp
  have h₂ : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]
    simp
  have htwo : ‖(2:ℂ)‖ = 2 := by norm_num
  constructor
  · rw [Complex.cos, norm_div, htwo]
    have h := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
    rw [h₁, h₂] at h
    linarith [Real.exp_le_exp.mpr (neg_le_abs z.im),
      Real.exp_le_exp.mpr (le_abs_self z.im)]
  · rw [Complex.sin, norm_div, htwo, norm_mul, Complex.norm_I, mul_one]
    have h := abs_norm_sub_norm_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
    rw [h₁, h₂] at h
    have hbig : 2 ≤ Real.exp |z.im| := by linarith [Real.add_one_le_exp |z.im|]
    have hsmall : Real.exp (-|z.im|) ≤ 1 := by
      exact (Real.exp_le_exp.mpr (neg_nonpos.mpr (abs_nonneg _))).trans_eq Real.exp_zero
    have hdiff : Real.exp |z.im| - Real.exp (-|z.im|) ≤
        |Real.exp z.im - Real.exp (-z.im)| := by
      rcases le_total 0 z.im with hn | hn
      · rw [abs_of_nonneg hn]
        exact le_abs_self _
      · rw [abs_of_nonpos hn, neg_neg, abs_sub_comm]
        exact le_abs_self _
    linarith

/-- The gap in exponents gives at least one power of exponential decay.
The estimate treats the upper and lower half planes at once. -/
private theorem kernel_decay (c l : ℕ) (hc : c < l) (z : ℂ) {y : ℝ}
    (hy : 1 ≤ y) (hzy : |z.im| = y) : ‖kernel c l z‖ ≤ 4^l / Real.exp y := by
  let w := (π : ℂ) * z
  let E := Real.exp |w.im|
  have hyt : y ≤ |w.im| := by
    have hw : w.im = π * z.im := by simp [w, Complex.mul_im]
    rw [hw, abs_mul, abs_of_pos Real.pi_pos, hzy]
    exact le_mul_of_one_le_left (zero_le_one.trans hy) (by linarith [Real.two_le_pi])
  have hE : 1 ≤ E := Real.one_le_exp (zero_le_one.trans (hy.trans hyt))
  have hE0 := zero_lt_one.trans_le hE
  obtain ⟨hcos, hsin⟩ := trig_bounds w (hy.trans hyt)
  change ‖Complex.cos w ^ c / Complex.sin w ^ l‖ ≤ _
  rw [norm_div, norm_pow, norm_pow]
  calc
    _ ≤ E ^ c / (E / 4) ^ l := by
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hcos c)
        (by positivity) (pow_le_pow_left₀ (by positivity) hsin l)
    _ = E ^ c * 4 ^ l / E ^ l := by rw [div_pow, div_div_eq_mul_div]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (Real.exp_pos _)]
      calc
        _ ≤ E ^ c * 4 ^ l * E :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hyt) (by positivity)
        _ = 4 ^ l * E ^ (c+1) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE hc) (by positivity)

/-- Uniform quadratic decay along both horizontal edges of the strip. -/
theorem decay (P : ℚ[X]) (c l : ℕ) (hc : c < l) (a b : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ x ∈ Set.Icc a b,
      ‖integrand P c l ((x:ℂ) + y * Complex.I)‖ ≤ 1/y^2 ∧
      ‖integrand P c l ((x:ℂ) - y * Complex.I)‖ ≤ 1/y^2 := by
  obtain ⟨K, d, hK, hd⟩ := polynomial_growth P
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (-a),
    eventually_ge_atTop b, (Real.tendsto_exp_div_pow_atTop (d+2)).eventually
      (eventually_ge_atTop (K * 4^l))] with y hy ha hb hexp
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have bound (z : ℂ) (hn : ‖z‖ ≤ 2*y) (hi : |z.im| = y) :
      ‖integrand P c l z‖ ≤ 1/y^2 := by
    rw [integrand, norm_mul]
    refine (mul_le_mul (hd y hy z hn) (kernel_decay c l hc z hy hi)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    have hh : K * 4^l * y^(d+2) ≤ Real.exp y :=
      (le_div_iff₀ (by positivity : 0 < y^(d+2))).mp hexp
    rw [pow_add] at hh
    exact le_trans (le_of_eq (by ring)) hh
  intro x hx
  have hxy : |x| ≤ y := abs_le.mpr ⟨by linarith [hx.1], hx.2.trans hb⟩
  have hn : ‖(x:ℂ)‖ + ‖(y:ℂ) * Complex.I‖ ≤ 2*y := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy0, two_mul]
    exact add_le_add hxy le_rfl
  exact ⟨bound _ ((norm_add_le _ _).trans hn) (by simp [abs_of_pos hy0]),
    bound _ ((norm_sub_le _ _).trans hn) (by simp [abs_of_pos hy0])⟩

/-- On a pole-free vertical line the integrand is continuous. The compact
middle segment and the two tail bounds together give an integrable
majorant of the form `C / (1 + y^2)`. -/
theorem integrable_of_decay (f : ℂ → ℂ) (a : ℝ)
    (hd : ∀ z : ℂ, z.re = a → DifferentiableAt ℂ f z)
    (hdec : ∀ᶠ y : ℝ in atTop, ‖f ((a:ℂ) + y * Complex.I)‖ ≤ 1/y^2 ∧
      ‖f ((a:ℂ) - y * Complex.I)‖ ≤ 1/y^2) :
    Integrable (fun y : ℝ ↦ f (a + y * Complex.I)) := by
  let F (y : ℝ) := f (a + y * Complex.I)
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ContinuousAt.comp (f := fun u : ℝ ↦ (a:ℂ) + u * Complex.I) (x := y)
      (hd (a + y * Complex.I) (by simp)).continuousAt (by fun_prop)
  let G (y : ℝ) := ‖F y‖ * (1 + y^2)
  have hG : Continuous G := hF.norm.mul (continuous_const.add (continuous_id.pow 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdec.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -N) (b := N)).exists_bound_of_continuousOn
    hG.continuousOn
  have htail (y : ℝ) (hy : N ≤ y) : G y ≤ 2 ∧ G (-y) ≤ 2 := by
    obtain ⟨⟨hp, hm⟩, hy'⟩ := hN y hy
    have hys : 1 ≤ y^2 := one_le_pow₀ hy'
    have haux (z : ℂ) (hz : ‖z‖ ≤ 1/y^2) : ‖z‖ * (1 + y^2) ≤ 2 := by
      refine (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ 1+y^2)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < y^2)]
      linarith
    exact ⟨haux _ hp, by simpa [G, F, neg_mul, sub_eq_add_neg] using haux _ hm⟩
  have bound (y : ℝ) : G y ≤ max 2 B := by
    rcases le_total N y with hy | hy
    · exact (htail y hy).1.trans (le_max_left _ _)
    rcases le_total N (-y) with hy' | hy'
    · have h := (htail (-y) hy').2
      rw [neg_neg] at h
      exact h.trans (le_max_left _ _)
    exact (le_abs_self (G y)).trans ((hB y ⟨by linarith, hy⟩).trans (le_max_right _ _))
  refine (integrable_inv_one_add_sq.const_mul (max 2 B)).mono'
    hF.aestronglyMeasurable (Eventually.of_forall ?_)
  intro y
  change ‖F y‖ ≤ max 2 B * (1 + y^2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact bound y

end BinomialPowerSums.NegativeKernel
