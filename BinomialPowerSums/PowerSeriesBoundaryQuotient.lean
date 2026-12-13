import BinomialPowerSums.PositiveSeriesBoundary
import BinomialPowerSums.ScalarSeriesDerivatives

/-! # An obstruction to an analytic quotient at a positive boundary

The first derivative whose nonnegative coefficient sum diverges determines
the boundary value of any analytic quotient.  If the coefficient ratio and
the ratio of the convergent boundary sums disagree, such a quotient cannot
exist.  All convergence and positivity assumptions are explicit.
-/

namespace BinomialPowerSums.PowerSeriesBoundaryQuotient
open Filter Topology Finset
open PositiveSeriesBoundary ScalarSeriesDerivatives
noncomputable section
set_option maxHeartbeats 800000

theorem mem_unit_eball {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    x ∈ Metric.eball (0:ℝ) 1 := by
  simpa only [Metric.mem_eball,edist_dist,dist_zero_right,Real.norm_eq_abs,
    abs_of_nonneg hx,ENNReal.ofReal_lt_one] using hx1

theorem derivative_eq_value {a : ℕ → ℝ} {C : ℝ} (hb : ∀ n,|a n| ≤ C)
    (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    iteratedDeriv k (value a) x = value (coefficients a k) x :=
  (hasSum_iteratedDeriv (bounded_powerSeries hb) k (mem_unit_eball hx hx1)).tsum_eq.symm

theorem tendsto_derivative_of_summable {a : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n,|a n| ≤ C) (k : ℕ) (hs : Summable (coefficients a k)) :
    Tendsto (iteratedDeriv k (value a)) (𝓝[<] 1)
      (𝓝 (∑' n,coefficients a k n)) := by
  apply (tendsto_value_of_summable hs).congr'
  filter_upwards [eventually_in_unit_interval] with x hx
  exact (derivative_eq_value hb k hx.1 hx.2).symm

theorem tendsto_derivative_atTop {a : ℕ → ℝ} {C : ℝ}
    (hb : ∀ n,|a n| ≤ C) (ha : ∀ n,0 ≤ a n)
    (k : ℕ) (hs : ¬Summable (coefficients a k)) :
    Tendsto (iteratedDeriv k (value a)) (𝓝[<] 1) atTop := by
  have hpos (n : ℕ) : 0 ≤ coefficients a k n := by
    exact mul_nonneg (Nat.cast_nonneg _) (ha _)
  have hconv (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
      Summable (fun n ↦ coefficients a k n*x^n) :=
    (hasSum_iteratedDeriv (bounded_powerSeries hb) k (mem_unit_eball hx hx1)).summable
  apply (tendsto_value_atTop hpos hs hconv).congr'
  filter_upwards [eventually_in_unit_interval] with x hx
  exact (derivative_eq_value hb k hx.1 hx.2).symm

private theorem eventually_derivative_eq {f g : ℝ → ℝ}
    (h : f =ᶠ[𝓝[<] 1] g) (k : ℕ) :
    iteratedDeriv k f =ᶠ[𝓝[<] 1] iteratedDeriv k g := by
  obtain ⟨l,hl,hI⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  have hEq : Set.EqOn f g (Set.Ioo l 1) := fun x hx ↦ hI hx
  filter_upwards [Ioo_mem_nhdsLT hl] with x hx
  exact hEq.iteratedDeriv_of_isOpen isOpen_Ioo k hx

/-- The highest divergent derivative of an analytic product sees only the
value of its analytic factor. Lower derivatives contribute a vanishing ratio. -/
theorem tendsto_derivative_product_ratio {f g q : ℝ → ℝ} (m : ℕ)
    (hf : ∀ x : ℝ,0 ≤ x → x < 1 → AnalyticAt ℝ f x)
    (hq : AnalyticAt ℝ q 1)
    (heq : g =ᶠ[𝓝[<] 1] (fun x ↦ q x*f x))
    (htop : Tendsto (iteratedDeriv m f) (𝓝[<] 1) atTop)
    (hlow : ∀ j,j < m → ∃ v : ℝ,
      Tendsto (iteratedDeriv j f) (𝓝[<] 1) (𝓝 v)) :
    Tendsto (fun x ↦ iteratedDeriv m g x/iteratedDeriv m f x)
      (𝓝[<] 1) (𝓝 (q 1)) := by
  have hterm (i : ℕ) (hi : i ∈ range m) :
      Tendsto (fun x ↦ ((m.choose (i+1):ℝ)*iteratedDeriv (i+1) q x*
        iteratedDeriv (m-(i+1)) f x)/iteratedDeriv m f x)
        (𝓝[<] 1) (𝓝 0) := by
    have hij : m-(i+1) < m := by have := mem_range.mp hi; omega
    obtain ⟨v,hv⟩ := hlow _ hij
    have hqi : Tendsto (iteratedDeriv (i+1) q) (𝓝[<] 1)
        (𝓝 (iteratedDeriv (i+1) q 1)) := by
      simpa only [iteratedDeriv_eq_iterate] using
        (hq.iterated_deriv (i+1)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ((hqi.const_mul _).mul hv).div_atTop htop
  have hsum : Tendsto (fun x ↦ ∑ i ∈ range m,
      ((m.choose (i+1):ℝ)*iteratedDeriv (i+1) q x*
        iteratedDeriv (m-(i+1)) f x)/iteratedDeriv m f x)
      (𝓝[<] 1) (𝓝 0) := by
    simpa using tendsto_finsetSum (range m) hterm
  have ht := (hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add hsum
  simp only [add_zero] at ht
  apply ht.congr'
  have hqe : ∀ᶠ x : ℝ in 𝓝[<] 1,AnalyticAt ℝ q x :=
    nhdsWithin_le_nhds ((isOpen_analyticAt ℝ q).mem_nhds hq)
  filter_upwards [eventually_in_unit_interval,hqe,htop.eventually_gt_atTop 0,
    eventually_derivative_eq heq m] with x hx hqx hp hd
  rw [hd,iteratedDeriv_fun_mul hqx.contDiffAt (hf x hx.1 hx.2).contDiffAt,
    sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,iteratedDeriv_zero,one_mul,Nat.sub_zero]
  simp only [div_eq_mul_inv,Finset.sum_mul,add_mul]
  rw [mul_assoc (q x),mul_inv_cancel₀ hp.ne',mul_one]
  exact add_comm _ _

/-- A positive power series whose first divergent derivative has coefficient
ratio `L` cannot admit an analytic quotient with a different boundary ratio. -/
theorem no_analytic_factor {a b : ℕ → ℝ} {A B L : ℝ}
    (ha : ∀ n,0 < a n) (hba : ∀ n,|a n| ≤ A) (hbb : ∀ n,|b n| ≤ B)
    (hsa : Summable a) (hsb : Summable b)
    (hdiv : ∃ m,¬Summable (coefficients a m))
    (hlim : Tendsto (fun n ↦ b n/a n) atTop (𝓝 L))
    (hgap : (∑' n,b n) ≠ L*(∑' n,a n)) :
    ¬∃ q : ℝ → ℝ,AnalyticAt ℝ q 1 ∧
      value b =ᶠ[𝓝[<] 1] (fun x ↦ q x*value a x) := by
  classical
  rintro ⟨q,hq,heq⟩
  let m := Nat.find hdiv
  have hm : ¬Summable (coefficients a m) := Nat.find_spec hdiv
  have hlow (j : ℕ) (hj : j < m) : Summable (coefficients a j) := by
    by_contra hn
    exact Nat.find_min hdiv hj hn
  have htop := tendsto_derivative_atTop hba (fun n ↦ (ha n).le) m hm
  have hqlim := tendsto_derivative_product_ratio m
    (fun x hx hx1 ↦ (bounded_powerSeries hba).analyticAt_of_mem (mem_unit_eball hx hx1))
    hq heq htop (fun j hj ↦ ⟨_,tendsto_derivative_of_summable hba j (hlow j hj)⟩)
  have hfac (n : ℕ) : (0:ℝ) < ((n+m).descFactorial m:ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : m ≤ n+m)
  have hpa (n : ℕ) : 0 < coefficients a m n := mul_pos (hfac n) (ha _)
  have hratio : Tendsto (fun n ↦ coefficients b m n/coefficients a m n)
      atTop (𝓝 L) := by
    have h := hlim.comp (tendsto_add_atTop_nat m)
    simpa only [coefficients,mul_div_mul_left _ _ (ne_of_gt (hfac _)),Function.comp_def] using h
  have hconv (c : ℕ → ℝ) (C : ℝ) (hb : ∀ n,|c n| ≤ C)
      (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
      Summable (fun n ↦ coefficients c m n*x^n) :=
    (hasSum_iteratedDeriv (bounded_powerSeries hb) m (mem_unit_eball hx hx1)).summable
  have hvalues := tendsto_value_ratio hpa hratio
    (tendsto_value_atTop (fun n ↦ (hpa n).le) hm (hconv a A hba))
    (hconv a A hba) (hconv b B hbb)
  have hderiv : Tendsto (fun x ↦ iteratedDeriv m (value b) x/
      iteratedDeriv m (value a) x) (𝓝[<] 1) (𝓝 L) := by
    apply hvalues.congr'
    filter_upwards [eventually_in_unit_interval] with x hx
    rw [derivative_eq_value hba m hx.1 hx.2,derivative_eq_value hbb m hx.1 hx.2]
  have hqL : q 1 = L := tendsto_nhds_unique hqlim hderiv
  have he : (∑' n,b n) = q 1*(∑' n,a n) := by
    apply tendsto_nhds_unique (tendsto_value_of_summable hsb)
    exact ((hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_value_of_summable hsa)).congr' heq.symm
  exact hgap (by simpa only [hqL] using he)

end
end BinomialPowerSums.PowerSeriesBoundaryQuotient
