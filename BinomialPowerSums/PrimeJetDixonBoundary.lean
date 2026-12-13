import BinomialPowerSums.AlternatingCubes
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic

/-! # Boundary growth of the Dixon cubic series

After normalization by `27^n`, the ratio of successive coefficients
is `(3n+1)(3n+2)/(9(n+1)^2)`. The lower barrier `9/(36n+8)` works from
the first positive index on. Comparing with the logarithm then gives
slow unbounded growth along the real radius.
-/

namespace BinomialPowerSums.PrimeJet.Dixon

open Filter Topology
noncomputable section

def normalized (n : ℕ) : ℝ := (alternating 3 n : ℝ) / 27^n

private theorem norm_step (n : ℕ) :
    9 * ((n:ℝ)+1)^2 * normalized (n+1) =
    (3*(n:ℝ)+1)*(3*n+2) * normalized n := by
  have h : ((n : ℝ)+1)^2 * (alternating 3 (n+1) : ℝ) =
      3*(3*(n : ℝ)+1)*(3*n+2) * (alternating 3 n : ℝ) := by
    exact_mod_cast alternating_three_step n
  unfold normalized
  rw [pow_succ,← mul_div_assoc,← mul_div_assoc,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (9 * 27^n) * h

private theorem barriers (n : ℕ) :
    (0 < n → 9/(36*(n:ℝ)+8) ≤ normalized n) ∧ normalized n ≤ 1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [normalized]
  | succ n ih =>
    have ha : 0 < (3*(n:ℝ)+1)*(3*n+2) := by positivity
    have hd : 0 < 9 * ((n:ℝ)+1)^2 := by positivity
    constructor
    · intro _
      by_cases hz : n = 0
      · subst n
        have h := norm_step 0
        norm_num [show normalized 0 = 1 by norm_num [normalized]] at h ⊢
        linarith
      apply (mul_le_mul_iff_right₀ hd).mp
      rw [norm_step]
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih.1 (by omega)) ha.le)
      push_cast
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · apply (mul_le_mul_iff_right₀ hd).mp
      rw [norm_step]
      apply le_trans (mul_le_mul_of_nonneg_left ih.2 ha.le)
      push_cast
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Bounds uniform from the constant term onwards. -/
theorem dixon_bounds (n : ℕ) :
    1/(4*(n:ℝ)+1) ≤ normalized n ∧ normalized n ≤ 1/((n:ℝ)+1) := by
  refine ⟨?_,(barriers n).2⟩
  by_cases hn : n = 0
  · simp [normalized,hn]
  apply le_trans _ ((barriers n).1 (by omega))
  field_simp
  linarith

def radius (t : ℝ) : ℝ := 1 - Real.exp (-t)

def radial (t : ℝ) : ℝ := ∑' n, normalized n * radius t ^ n

theorem radius_limit : Tendsto radius atTop (𝓝 1) := by
  unfold radius
  simpa using
    (tendsto_const_nhds (x := (1:ℝ))).sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

theorem radial_estimate : ∀ᶠ t in atTop,
    HasSum (fun n : ℕ ↦ (alternating 3 n : ℂ) * ((radius t : ℂ)/27)^n) (radial t : ℂ) ∧
    t/4 ≤ radial t ∧ radial t ≤ 2*t := by
  filter_upwards [radius_limit.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with t ht
  have ht' : 1/2 < radius t := ht
  have hp : 0 < radius t := by linarith
  have hl : |radius t| < 1 := by
    rw [abs_of_pos hp, radius]
    linarith [Real.exp_pos (-t)]
  have hlog : HasSum (fun n : ℕ ↦ radius t^(n+1) / ((n:ℝ)+1)) t := by
    simpa [radius] using Real.hasSum_pow_div_log_of_abs_lt_one hl
  have hmain : HasSum (fun n : ℕ ↦ radius t^n / ((n:ℝ)+1)) (t / radius t) := by
    convert! hlog.mul_right (radius t)⁻¹ using 1
    · ext n
      rw [pow_succ]
      field_simp
  have hu (n : ℕ) : normalized n * radius t^n ≤ radius t^n / ((n:ℝ)+1) := by
    simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_right (dixon_bounds n).2 (pow_pos hp n).le
  have hn (n : ℕ) : 0 ≤ normalized n * radius t^n := by
    exact mul_nonneg (le_trans (by positivity) (dixon_bounds n).1) (pow_pos hp n).le
  have hm : HasSum (fun n : ℕ ↦ normalized n * radius t^n) (radial t) :=
    (hmain.summable.of_nonneg_of_le hn hu).hasSum
  refine ⟨?_, ?_, ?_⟩
  · have h := Complex.ofRealCLM.hasSum hm
    convert! h using 1
    ext n
    change _ = ((normalized n * radius t^n : ℝ) : ℂ)
    simp [normalized, mul_pow, div_eq_mul_inv, mul_assoc, mul_comm]
  · have he : t / radius t ≤ 4 * radial t := by
      apply hasSum_le _ hmain (hm.mul_left 4)
      intro n
      have h0 : 1/((n:ℝ)+1) ≤ 4 * normalized n := by
        apply le_trans _ (mul_le_mul_of_nonneg_left (dixon_bounds n).1 (by norm_num : (0:ℝ) ≤ 4))
        field_simp
        linarith
      simpa [mul_assoc, div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left h0 (pow_pos hp n).le
    have h1 : radius t ≤ 1 := (le_abs_self _).trans hl.le
    have h2 : 0 ≤ radial t := hasSum_le hn hasSum_zero hm
    have h3 := (div_le_iff₀ hp).mp he
    nlinarith
  · have he : radial t ≤ t / radius t := hasSum_le hu hm hmain
    have h2 : 0 ≤ radial t := hasSum_le hn hasSum_zero hm
    have h3 := (le_div_iff₀ hp).mp he
    nlinarith

theorem radial_limit : Tendsto radial atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (4*b), radial_estimate] with t ht he
  exact (show b ≤ t/4 by linarith).trans he.2.1

theorem radial_slow (n : ℕ) :
    Tendsto (fun t ↦ Real.exp (-t) * radial t ^ n) atTop (𝓝 0) := by
  have hu : Tendsto (fun t ↦ Real.exp (-t) * (2*t)^n) atTop (𝓝 0) := by
    simpa [mul_pow, mul_assoc, mul_comm, mul_left_comm] using
      (tendsto_const_nhds (x := (2:ℝ)^n)).mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [radial_limit.eventually (eventually_ge_atTop 0)] with t ht
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg ht _)
  · filter_upwards [radial_limit.eventually (eventually_ge_atTop 0), radial_estimate] with t ht he
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht he.2.2 _) (Real.exp_pos _).le

end
end BinomialPowerSums.PrimeJet.Dixon
