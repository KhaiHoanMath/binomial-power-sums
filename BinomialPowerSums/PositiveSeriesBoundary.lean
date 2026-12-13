import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Boundary limits of positive power series

These elementary Abelian lemmas keep the convergence hypotheses explicit.
They will be used for derivatives of the actual binomial harmonic series.
-/

namespace BinomialPowerSums.PositiveSeriesBoundary
open Filter Topology Finset
noncomputable section

def value (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n, a n*x^n

theorem eventually_in_unit_interval :
    ∀ᶠ x : ℝ in 𝓝[<] 1, 0 ≤ x ∧ x < 1 := by
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x from
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1)))]
    with x hx hx0
  exact ⟨le_of_lt hx0,hx⟩

theorem tendsto_value_of_summable {a : ℕ → ℝ} (ha : Summable a) :
    Tendsto (value a) (𝓝[<] 1) (𝓝 (∑' n,a n)) := by
  apply tendsto_tsum_of_dominated_convergence ha.norm
  · intro n
    have ht : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [one_pow,mul_one] using ht.pow n |>.const_mul (a n)
  · filter_upwards [eventually_in_unit_interval] with x hx n
    simp only [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2.le)

/-- A divergent nonnegative boundary sum tends to positive infinity
from inside the interval of convergence. -/
theorem tendsto_value_atTop {a : ℕ → ℝ} (ha : ∀ n,0 ≤ a n)
    (hdiv : ¬Summable a)
    (hs : ∀ x : ℝ,0 ≤ x → x < 1 → Summable (fun n ↦ a n*x^n)) :
    Tendsto (value a) (𝓝[<] 1) atTop := by
  rw [tendsto_atTop]
  intro M
  have hpartial := (not_summable_iff_tendsto_nat_atTop_of_nonneg ha).mp hdiv
  obtain ⟨N,hN⟩ := (hpartial.eventually_gt_atTop M).exists
  have hp : ContinuousAt (fun x : ℝ ↦ ∑ n ∈ range N,a n*x^n) 1 := by
    fun_prop
  have he : (∑ n ∈ range N,a n*(1:ℝ)^n) = ∑ n ∈ range N,a n := by simp
  have hgt : ∀ᶠ x : ℝ in 𝓝 1,M < ∑ n ∈ range N,a n*x^n :=
    hp.tendsto.eventually_const_lt (by simpa only [he] using hN)
  filter_upwards [eventually_in_unit_interval,hgt.filter_mono nhdsWithin_le_nhds]
    with x hx hxM
  exact hxM.le.trans ((hs x hx.1 hx.2).sum_le_tsum (range N)
    (fun n _ ↦ mul_nonneg (ha n) (pow_nonneg hx.1 _)))

private theorem ratio_error_bound (a b : ℕ → ℝ) (L ε : ℝ) (N : ℕ)
    (ha : ∀ n,0 ≤ a n) (hε : 0 ≤ ε)
    (he : ∀ n,N ≤ n → |b n-L*a n| ≤ ε*a n)
    (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1)
    (hsa : Summable (fun n ↦ a n*x^n))
    (hsb : Summable (fun n ↦ b n*x^n)) :
    |value b x-L*value a x| ≤
      (∑ n ∈ range N,|b n-L*a n|)+ε*value a x := by
  let c (n : ℕ) : ℝ := b n-L*a n
  let p (n : ℕ) : ℝ := if n ∈ range N then |c n| else 0
  have hsp : Summable p := summable_of_ne_finset_zero (s := range N)
    (fun n hn ↦ by simp only [p,if_neg hn])
  have hsc : Summable (fun n ↦ c n*x^n) := by
    simpa only [c,sub_mul,mul_assoc] using hsb.sub (hsa.mul_left L)
  have hp (n : ℕ) : |c n*x^n| ≤ p n+ε*(a n*x^n) := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hx.1 _)]
    by_cases hn : n ∈ range N
    · simp only [p,if_pos hn]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
        (le_add_of_nonneg_right (mul_nonneg hε (mul_nonneg (ha n) (pow_nonneg hx.1 _))))
    · simp only [p,if_neg hn,zero_add]
      have hn' : N ≤ n := by simpa only [mem_range,not_lt] using hn
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (he n hn') (pow_nonneg hx.1 _)
  have hb := hsc.norm.tsum_le_tsum (fun n ↦ by simpa only [Real.norm_eq_abs] using hp n)
    (hsp.add (hsa.mul_left ε))
  have hval : value b x-L*value a x = ∑' n,c n*x^n := by
    rw [value,value,← tsum_mul_left,← hsb.tsum_sub (hsa.mul_left L)]
    apply tsum_congr
    intro n
    dsimp only [c]
    ring
  rw [hval]
  apply le_trans (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsc.norm) _
  rw [hsp.tsum_add (hsa.mul_left ε),tsum_mul_left] at hb
  have hpv : ∑' n,p n = ∑ n ∈ range N,|c n| := by
    rw [tsum_eq_sum (s := range N) (fun n hn ↦ by simp only [p,if_neg hn])]
    exact sum_congr rfl (fun n hn ↦ by simp only [p,if_pos hn])
  simpa only [hpv,c,value,Real.norm_eq_abs] using hb

/-- An elementary ratio form of Abel's theorem for a divergent positive
denominator. The input is the coefficient ratio, not a Tauberian converse. -/
theorem tendsto_value_ratio {a b : ℕ → ℝ} {L : ℝ}
    (ha : ∀ n,0 < a n)
    (hlim : Tendsto (fun n ↦ b n/a n) atTop (𝓝 L))
    (hdiv : Tendsto (value a) (𝓝[<] 1) atTop)
    (hsa : ∀ x : ℝ,0 ≤ x → x < 1 → Summable (fun n ↦ a n*x^n))
    (hsb : ∀ x : ℝ,0 ≤ x → x < 1 → Summable (fun n ↦ b n*x^n)) :
    Tendsto (fun x ↦ value b x/value a x) (𝓝[<] 1) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim (ε/2) (by positivity)
  let C := ∑ n ∈ range N,|b n-L*a n|
  have hsmall : Tendsto (fun x ↦ C/value a x) (𝓝[<] 1) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdiv
  have hsmall' := hsmall.eventually_lt_const (by positivity : (0:ℝ) < ε/2)
  filter_upwards [eventually_in_unit_interval,hdiv.eventually_gt_atTop 0,hsmall']
    with x hx hp hC
  have he (n : ℕ) (hn : N ≤ n) : |b n-L*a n| ≤ (ε/2)*a n := by
    have h := hN n hn
    rw [Real.dist_eq,div_sub' (ne_of_gt (ha n)),abs_div,
      abs_of_pos (ha n)] at h
    simpa only [mul_comm (a n) L] using ((div_lt_iff₀ (ha n)).mp h).le
  have hb := ratio_error_bound a b L (ε/2) N (fun n ↦ (ha n).le)
    (by positivity) he x ⟨hx.1,hx.2.le⟩ (hsa x hx.1 hx.2) (hsb x hx.1 hx.2)
  rw [Real.dist_eq,div_sub' hp.ne',abs_div,abs_of_pos hp]
  rw [mul_comm (value a x) L]
  calc
    _ ≤ (C+(ε/2)*value a x)/value a x := div_le_div_of_nonneg_right hb hp.le
    _ = C/value a x+ε/2 := by field_simp
    _ < ε := by linarith

end
end BinomialPowerSums.PositiveSeriesBoundary
