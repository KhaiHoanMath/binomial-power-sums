import BinomialPowerSums.AlternatingMaximum
import BinomialPowerSums.EndpointMoments

/-! # The negative endpoint of the ordinary torus measure

The first negative critical value is the global minimum of the real symbol.
After a real translation beyond the upper endpoint, consecutive signed
moments have a ratio tending to this translated minimum.
-/

namespace BinomialPowerSums.TorusSymbol
open Complex AddCircle Spectra Set Filter Topology MeasureTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem stationary_min (x : ι → UnitAddCircle)
    (hM : ∀ y : ι → UnitAddCircle, 2*(torusProduct x).re ≤ 2*(torusProduct y).re) :
    AngularStationary 1 (circleCoord ∘ x) := by
  intro i
  let z := circleCoord ∘ x
  let g := fun t : ℝ ↦ symbol 1 (rotate z i t)
  have hz (j : ι) : ‖z j‖ = 1 := Circle.norm_coe _
  have hrot (t : ℝ) (j : ι) : ‖rotate z i t j‖ = 1 := by
    by_cases he : j=i
    · subst j; simp [rotate, hz, norm_exp_ofReal_mul_I]
    · simp [rotate, Function.update_of_ne he, hz]
  have hval (t : ℝ) (y : ι → UnitAddCircle) (hy : circleCoord ∘ y = rotate z i t) :
      g t = (2*(torusProduct y).re : ℝ) := by
    change symbol 1 (rotate z i t) = _
    rw [← hy, ordinary_symbol_real]
  have hreal (t : ℝ) : ((g t).re : ℂ) = g t := by
    obtain ⟨y,hy⟩ := circleCoord_tuple (hrot t)
    rw [hval t y hy, Complex.ofReal_re]
  have hmin : IsLocalMin (fun t : ℝ ↦ (g t).re) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    obtain ⟨y,hy⟩ := circleCoord_tuple (hrot t)
    have h0 : z = rotate z i 0 := by simp [rotate]
    change (g 0).re ≤ (g t).re
    rw [hval t y hy, hval 0 x h0]
    exact hM y
  change deriv g 0 = 0
  by_cases h : DifferentiableAt ℝ g 0
  · have hr := (Complex.reCLM.differentiableAt.comp 0 h).hasDerivAt
    change HasDerivAt (fun t ↦ (g t).re) (deriv (fun t ↦ (g t).re) 0) 0 at hr
    rw [hmin.deriv_eq_zero] at hr
    simpa only [hreal, Complex.ofReal_zero] using hr.ofReal_comp.deriv
  · exact deriv_zero_of_not_differentiableAt h

private theorem first_negative {r : ℕ} (hr : 3 ≤ r) : ordinaryValue r 1 < 0 := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h : 0 < Real.cos (Real.pi/r) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_nonneg Real.pi_pos.le (Nat.cast_nonneg r : (0:ℝ) ≤ r)], by
    rw [div_lt_iff₀ (by positivity : 0 < (r:ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left hr' Real.pi_pos.le, Real.pi_pos]⟩
  rw [ordinaryValue_eq]
  simp only [pow_one, Nat.cast_one, mul_one, neg_one_mul, neg_lt_zero]
  positivity

/-- The first negative critical value is the global minimum of the ordinary symbol. -/
theorem ordinary_minimum (r : ℕ) (hr : 3 ≤ r) :
    (∀ x : Fin (r-1) → UnitAddCircle, ordinaryValue r 1 ≤ 2*(torusProduct x).re) ∧
      ∃ x : Fin (r-1) → UnitAddCircle, 2*(torusProduct x).re = ordinaryValue r 1 := by
  let d := r-1
  have hd : Fintype.card (Fin d) + 1 = r := by simp [d]; omega
  let : Nonempty (Fin d) := ⟨⟨0, by dsimp [d]; omega⟩⟩
  let f := fun x : Fin d → UnitAddCircle ↦ 2*(torusProduct x).re
  have hcrit (v : ℝ) := ordinary_critical_values (Fin d) (v:ℂ)
  let j : Fin ((r+1)/2) := ⟨1,by omega⟩
  have hcrit₀ := hcrit (ordinaryValue r 1)
  rw [hd] at hcrit₀
  obtain ⟨_,w,hw,_,hv⟩ := hcrit₀.mpr ⟨j,rfl⟩
  obtain ⟨y,hy⟩ := circleCoord_tuple hw
  have hy' : f y = ordinaryValue r 1 := by
    apply Complex.ofReal_injective
    rw [← ordinary_symbol_real, hy, hv]
  have hc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have hmin (u) : f x ≤ f u := hm (mem_univ u)
  have hn : f x < 0 := (hmin y).trans_lt (hy' ▸ first_negative hr)
  have hcrit₁ := hcrit (f x)
  rw [hd] at hcrit₁
  obtain ⟨k,hk⟩ := hcrit₁.mp ⟨Complex.ofReal_ne_zero.mpr hn.ne,
    circleCoord ∘ x, fun _ ↦ Circle.norm_coe _, stationary_min x hmin, ordinary_symbol_real x⟩
  have he := Complex.ofReal_injective hk
  have hk1 : j ≤ k := by
    by_contra! h
    have hk0 : k.val=0 := by change k.val < 1 at h; omega
    rw [hk0, ordinaryValue] at he
    simp [angle] at he
    linarith [show 0 < (2:ℝ)^r by positivity]
  have hb := (ordinary_abs_strictAnti r).antitone hk1
  change |ordinaryValue r k| ≤ |ordinaryValue r 1| at hb
  rw [he, abs_of_neg hn, abs_of_neg (first_negative hr)] at hb
  exact ⟨fun u ↦ (neg_le_neg_iff.mp hb).trans (hmin u), y, hy'⟩

omit [DecidableEq ι] in
/-- Pointwise upper bound on the ordinary real symbol. -/
theorem ordinary_symbol_upper (x : ι → UnitAddCircle) : 2*(torusProduct x).re ≤ 2^(Fintype.card ι+1) := by
  have h : ‖torusProduct x‖ ≤ 2^Fintype.card ι := by
    rw [torusProduct, norm_prod]
    calc
      _ ≤ ∏ _ : ι, (2:ℝ) := by
        apply Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
        intro i _
        simpa only [norm_one, show ‖circleCoord (x i)‖ = 1 from Circle.norm_coe _, one_add_one_eq_two]
          using norm_add_le (1:ℂ) (circleCoord (x i))
      _ = _ := by simp
  rw [pow_succ]
  linarith [(torusProduct x).re_le_norm]

/-- Signed moments of `P−c` detect the negative endpoint when `c` is above the symbol. -/
theorem shifted_ordinary_moment_ratio {r : ℕ} (hr : 3 ≤ r) {c : ℝ} (hc : 2^r < c) :
    let m := fun n : ℕ ↦ ∫ x : Fin (r-1) → UnitAddCircle,
      ((2*(torusProduct x).re - c : ℝ):ℂ)^n ∂torusHaar (Fin (r-1))
    (∀ n, m n ≠ 0) ∧ Tendsto (fun n ↦ m (n+1)/m n) atTop (𝓝 ((ordinaryValue r 1-c:ℝ):ℂ)) := by
  let d := r-1
  let f := fun x : Fin d → UnitAddCircle ↦ c - 2*(torusProduct x).re
  let A := c - ordinaryValue r 1
  have hd : Fintype.card (Fin d)+1 = r := by simp [d]; omega
  have hc0 : 0 < c := (show 0 < (2:ℝ)^r by positivity).trans hc
  have hA : 0 < A := sub_pos.mpr ((first_negative hr).trans hc0)
  have hpos (x) : 0 < f x := by
    have hb := ordinary_symbol_upper x
    rw [hd] at hb
    exact sub_pos.mpr (hb.trans_lt hc)
  obtain ⟨hb,x,hx⟩ := ordinary_minimum r hr
  have hlim := Moment.normalized_moment_ratio (torusHaar (Fin d)) (fun x ↦ f x/A)
    (by dsimp [f]; fun_prop) (fun x ↦ div_nonneg (hpos x).le hA.le)
    (fun x ↦ (div_le_one hA).mpr (sub_le_sub_left (hb x) c))
    ⟨x,by rw [show f x=A from congrArg (c-·) hx, div_self hA.ne']⟩
  let u := fun n : ℕ ↦ ∫ x, f x^n ∂torusHaar (Fin d)
  have hI (n : ℕ) : (∫ x, (f x/A)^n ∂torusHaar (Fin d)) = u n / A^n := by simp [u, div_pow, integral_div]
  simp only [hI] at hlim
  have h' := hlim.mul_const A
  rw [one_mul] at h'
  have hu : Tendsto (fun n ↦ u (n+1)/u n) atTop (𝓝 A) := by
    apply h'.congr'
    filter_upwards with n
    rw [pow_succ]
    field_simp [hA.ne']
  have hu0 (n : ℕ) : 0 < u n := by
    have hct : Continuous (fun x ↦ f x^n) := by dsimp [f]; fun_prop
    exact integral_pos_of_integrable_nonneg_nonzero hct
      (hct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x ↦ (pow_pos (hpos x) n).le) (x := x) (pow_pos (hpos x) n).ne'
  let m := fun n : ℕ ↦ ∫ x : Fin d → UnitAddCircle, ((2*(torusProduct x).re-c:ℝ):ℂ)^n ∂torusHaar (Fin d)
  have he (n : ℕ) : m n =
      (-1:ℂ)^n * (u n : ℂ) := by
    unfold m
    have H (x : Fin d → UnitAddCircle) : ((2*(torusProduct x).re-c:ℝ):ℂ) = -1 * (f x : ℂ) := by
      dsimp [f]; push_cast; ring
    simp only [H, mul_pow, integral_const_mul, ← Complex.ofReal_pow, integral_complex_ofReal, u]
  change (∀ n, m n ≠ 0) ∧ Tendsto (fun n ↦ m (n+1)/m n) atTop (𝓝 ((ordinaryValue r 1-c:ℝ):ℂ))
  simp only [he]
  refine ⟨fun n ↦ mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.ofReal_ne_zero.mpr (hu0 n).ne'), ?_⟩
  have hh := (hu.ofReal).neg
  convert hh using 1
  · funext n
    rw [pow_succ]
    push_cast
    field_simp
  · dsimp [A]; push_cast; ring_nf

end BinomialPowerSums.TorusSymbol
