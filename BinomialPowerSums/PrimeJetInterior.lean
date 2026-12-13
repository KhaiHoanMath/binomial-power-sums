import BinomialPowerSums.PrimeJetLogarithm
import BinomialPowerSums.PrimeJetDixonBoundary
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Nat.Choose.Bounds

/-! # Interior values along the Dixon radius

On the segment from zero to `1/27`, each ordinary seed of exponent
at most four is dominated termwise by the summable geometric series of
ratio `16/27`. Its limiting value is positive by the constant term.
-/

namespace BinomialPowerSums.PrimeJet.Dixon

open Filter Topology Finset

/-- Keep one binomial factor in the sum and bound all the rest by the
sum of the row. This gives the sharp exponential rate `2^r`. -/
theorem ordinary_bound {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ordinary r n ≤ (2^r)^n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  calc
    _ ≤ ∑ k ∈ range (n+1), (2^n)^s * n.choose k := by
      apply sum_le_sum
      intro k _
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.choose_le_two_pow n k) s)
    _ = (2^n)^(s+1) := by rw [← mul_sum,Nat.sum_range_choose,pow_succ]
    _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm]

/-- A nonnegative series with positive constant term and an exponential
bound of base strictly below 27 tends to a nonzero value at the endpoint. -/
theorem interior_of_bound (f : ℕ → ℕ) (hf : 0 < f 0) {B : ℕ} (hb : B < 27)
    (h : ∀ n, f n ≤ B^n) :
    ∃ u : ℝ → ℂ, ∃ a : ℂ, a ≠ 0 ∧ Tendsto u atTop (𝓝 a) ∧
      ∀ᶠ t : ℝ in atTop, Value ((radius t : ℂ)/27)
        (PowerSeries.mk fun n ↦ (f n : ℂ)) (u t) := by
  let g (n : ℕ) (x : ℝ) := (f n : ℝ) * (x/27)^n
  let F (x : ℝ) := ∑' n, g n x
  have hm : Summable (fun n : ℕ ↦ ((B:ℝ)/27)^n) := by
    apply summable_geometric_of_lt_one (by positivity)
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 27),one_mul]
    exact_mod_cast hb
  have hdom (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      ‖g n x‖ ≤ ((B:ℝ)/27)^n := by
    have hp := hx.1
    unfold g
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow, div_pow, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp hx.2)).trans
      (by exact_mod_cast h n)
  have hc : ContinuousOn F (Set.Icc (0:ℝ) 1) :=
    continuousOn_tsum (f := g) (fun _ ↦ by unfold g; fun_prop) hm hdom
  have hmem : ∀ᶠ t in atTop, radius t ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    unfold radius
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)),
      sub_le_self _ (Real.exp_pos _).le⟩
  have ht : Tendsto (fun t ↦ F (radius t)) atTop (𝓝 (F 1)) :=
    (hc 1 (Set.right_mem_Icc.mpr zero_le_one)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨radius_limit,hmem⟩)
  have hs (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : Summable (fun n ↦ g n x) :=
    hm.of_norm_bounded fun n ↦ hdom n x hx
  have hpos : 0 < F 1 := by
    apply lt_of_lt_of_le _ ((hs 1 (Set.right_mem_Icc.mpr zero_le_one)).le_tsum 0
      (fun _ _ ↦ by unfold g; positivity))
    unfold g
    positivity
  refine ⟨fun t ↦ (F (radius t):ℂ),(F 1:ℂ),Complex.ofReal_ne_zero.mpr hpos.ne',ht.ofReal,?_⟩
  filter_upwards [hmem] with t hrt
  unfold Value
  simpa [g,F] using Complex.ofRealCLM.hasSum (hs (radius t) hrt).hasSum

/-- The ordinary seeds through exponent four are regular and nonzero
at the positive singularity of the alternating cubic. -/
theorem ordinary_interior {r : ℕ} (hr0 : 0 < r) (hr : r ≤ 4) :
    ∃ u : ℝ → ℂ, ∃ a : ℂ, a ≠ 0 ∧ Tendsto u atTop (𝓝 a) ∧
      ∀ᶠ t : ℝ in atTop, Value ((radius t : ℂ)/27)
        (PowerSeries.mk fun n ↦ (ordinary r n : ℂ)) (u t) := by
  refine interior_of_bound (ordinary r) (ordinary_pos r 0) ?_ (ordinary_bound hr0)
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hr) (by decide)

end BinomialPowerSums.PrimeJet.Dixon
