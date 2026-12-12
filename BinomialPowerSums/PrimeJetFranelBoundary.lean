import BinomialPowerSums.OrdinaryCubes
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic

/-! # Boundary growth of the cubic Franel function

The three-term recurrence preserves two explicit rational comparison
sequences after normalization by the exponential factor. Thus the
function is squeezed between constant multiples of a logarithm on the
positive real radius.
-/

namespace BinomialPowerSums.PrimeJet

open Filter Topology
noncomputable section

def normalized (n : ℕ) : ℝ := (ordinary 3 n : ℝ) / 8^n

private theorem norm_step (n : ℕ) :
    8 * ((n:ℝ)+2)^2 * normalized (n+2) =
    (7*(n:ℝ)^2+21*n+16) * normalized (n+1) + ((n:ℝ)+1)^2 * normalized n := by
  have h : ((n : ℝ)+2)^2 * (ordinary 3 (n+2) : ℝ) =
      (7*(n : ℝ)^2+21*n+16) * (ordinary 3 (n+1) : ℝ) +
      8*((n : ℝ)+1)^2 * (ordinary 3 n : ℝ) := by exact_mod_cast ordinary_three_step n
  unfold normalized
  rw [pow_add, pow_succ]
  field_simp
  linear_combination (8 * 8^n) * h

/-- Two elementary barriers, uniform from the constant term onwards. -/
theorem franel_bounds (n : ℕ) :
    1/(4*(n:ℝ)+1) ≤ normalized n ∧ normalized n ≤ 1/((n:ℝ)+1) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [normalized]
  | one => norm_num [normalized]
  | more n ih ih' =>
    let A := 7*(n:ℝ)^2+21*n+16
    let B := ((n:ℝ)+1)^2
    have ha : 0 < A := by unfold A; positivity
    have hb : 0 < B := by unfold B; positivity
    have hd : 0 < 8 * ((n:ℝ)+2)^2 := by positivity
    constructor
    · apply (mul_le_mul_iff_right₀ hd).mp
      rw [norm_step]
      apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left ih'.1 ha.le)
        (mul_le_mul_of_nonneg_left ih.1 hb.le))
      unfold A B
      push_cast
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · apply (mul_le_mul_iff_right₀ hd).mp
      rw [norm_step]
      apply le_trans (add_le_add (mul_le_mul_of_nonneg_left ih'.2 ha.le)
        (mul_le_mul_of_nonneg_left ih.2 hb.le))
      unfold A B
      push_cast
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]

def radius (t : ℝ) : ℝ := 1 - Real.exp (-t)

def radial (t : ℝ) : ℝ := ∑' n, normalized n * radius t ^ n

theorem radius_limit : Tendsto radius atTop (𝓝 1) := by
  unfold radius
  simpa using
    (tendsto_const_nhds (x := (1:ℝ))).sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

theorem radial_estimate : ∀ᶠ t in atTop,
    HasSum (fun n : ℕ ↦ (ordinary 3 n : ℂ) * ((radius t : ℂ)/8)^n) (radial t : ℂ) ∧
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
      mul_le_mul_of_nonneg_right (franel_bounds n).2 (pow_pos hp n).le
  have hn (n : ℕ) : 0 ≤ normalized n * radius t^n := by unfold normalized; positivity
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
        apply le_trans _ (mul_le_mul_of_nonneg_left (franel_bounds n).1 (by norm_num : (0:ℝ) ≤ 4))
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
end BinomialPowerSums.PrimeJet
