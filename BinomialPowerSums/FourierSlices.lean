import BinomialPowerSums.Spectra
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Concentration of the Fourier slices in the alternating deformation

A slice with angular sum `s` is parametrized by its last `d = r−1` angles.
The compactly supported cosine kernel vanishes when the remaining angle falls
outside `[-π,π]`. Jensen's inequality and AM–GM locate its maximum at the
equal-angle tuple. Integrating powers gives the exponential rate of each slice.
-/

namespace BinomialPowerSums.FourierSlices

open Real Finset Set MeasureTheory Filter Topology

noncomputable section

/-- `2 cos(t/2)` on `[-π,π]`, extended continuously by zero to the real line. -/
def cosineWindow (t : ℝ) : ℝ := 2 * cos (max (-π) (min π t) / 2)

@[fun_prop] theorem continuous_cosineWindow : Continuous cosineWindow := by unfold cosineWindow; fun_prop

private theorem cosineWindow_nonneg (t : ℝ) : 0 ≤ cosineWindow t := by
  apply mul_nonneg (by norm_num : 0 ≤ (2:ℝ))
  apply cos_nonneg_of_mem_Icc
  constructor
  · linarith [le_max_left (-π) (min π t)]
  · have h := max_le (show -π ≤ π by linarith [pi_pos]) (min_le_left π t)
    linarith

private theorem cosineWindow_on {t : ℝ} (h : t ∈ Icc (-π) π) :
    cosineWindow t = 2*cos (t/2) := by simp [cosineWindow, min_eq_right h.2, max_eq_right h.1]

private theorem cosineWindow_off {t : ℝ} (h : t ∉ Icc (-π) π) : cosineWindow t = 0 := by
  have hp := Real.pi_pos
  by_cases ht : t < -π
  · rw [cosineWindow, min_eq_right (by linarith), max_eq_left ht.le, neg_div, cos_neg, cos_pi_div_two, mul_zero]
  · have h' : π < t := lt_of_not_ge (fun h' ↦ h ⟨le_of_not_gt ht,h'⟩)
    rw [cosineWindow, min_eq_left h'.le, max_eq_right (by linarith), cos_pi_div_two, mul_zero]

private theorem cosine_product_le {r : ℕ} (hr : 0 < r) (t : Fin r → ℝ)
    (h : ∀ i, t i ∈ Icc (-π) π) :
    ∏ i, (2*cos (t i/2)) ≤ (2*cos ((∑ i, t i)/(2*r)))^r := by
  let z := fun i ↦ 2*cos (t i/2)
  have hR : (0:ℝ) < r := by exact_mod_cast hr
  have ht (i) : t i/2 ∈ Icc (-(π/2)) (π/2) := by obtain ⟨hl,hu⟩ := h i; constructor <;> linarith
  have hz i : 0 ≤ z i := mul_nonneg (by norm_num) (cos_nonneg_of_mem_Icc (ht i))
  have ha := Real.geom_mean_le_arith_mean univ (fun _ : Fin r ↦ (1:ℝ)) z (by simp) (by simpa) (fun i _ ↦ hz i)
  simp only [Real.rpow_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] at ha
  have hw : (∑ _ : Fin r, ((r:ℝ)⁻¹)) = 1 := by simp [hR.ne']
  have hc := strictConcaveOn_cos_Icc.concaveOn.le_map_sum (t := univ)
    (w := fun _ : Fin r ↦ (r:ℝ)⁻¹) (p := fun i ↦ t i/2)
    (fun _ _ ↦ (inv_nonneg.mpr hR.le)) hw (fun i _ ↦ ht i)
  simp only [smul_eq_mul, ← mul_sum, ← sum_div] at hc
  have hm : (∑ i, z i)/(r:ℝ) ≤ 2*cos ((∑ i, t i)/(2*r)) := by
    rw [show (∑ i, z i) = 2 * ∑ i, cos (t i/2) by simp [z, mul_sum]]
    rw [show (∑ i, t i)/(2*r) = (r:ℝ)⁻¹ * ((∑ i, t i)/2) by ring]
    linarith [show 2 * (∑ i, cos (t i/2)) / (r:ℝ) = 2*((r:ℝ)⁻¹ * ∑ i, cos (t i/2)) by ring]
  have hp : 0 ≤ ∏ i, z i := prod_nonneg (fun i _ ↦ hz i)
  have hb := pow_le_pow_left₀ (rpow_nonneg hp _) (ha.trans hm) r
  simpa only [rpow_inv_natCast_pow hp hr.ne'] using hb

/-- Coordinates on the hyperplane of angular sum `s`. -/
def angles (s : ℝ) (x : Fin d → ℝ) : Fin (d+1) → ℝ := Fin.cons (s - ∑ i, x i) x

/-- Square of the product of cosine-window factors on the slice. -/
def sliceKernel (d : ℕ) (s : ℝ) (x : Fin d → ℝ) : ℝ :=
  ((∏ i, cosineWindow (angles s x i))^2)

@[fun_prop] theorem continuous_sliceKernel (d : ℕ) (s : ℝ) : Continuous (sliceKernel d s) := by
  unfold sliceKernel
  apply Continuous.pow
  apply continuous_finsetProd
  intro i _
  apply continuous_cosineWindow.comp
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change Continuous (fun x : Fin d → ℝ ↦ s - ∑ i, x i); fun_prop
  · change Continuous (fun x : Fin d → ℝ ↦ x j); fun_prop

/-- Exponential size at the equal-angle tuple. -/
def slicePeak (d : ℕ) (s : ℝ) : ℝ := (2*cos (s/(2*(d+1))))^(2*(d+1))

private theorem peak_nonneg (d : ℕ) (s : ℝ) : 0 ≤ slicePeak d s := by
  unfold slicePeak; rw [pow_mul]; positivity

/-- No tuple on the slice exceeds the equal-angle value. -/
theorem sliceKernel_le (d : ℕ) (s : ℝ) (x : Fin d → ℝ) : sliceKernel d s x ≤ slicePeak d s := by
  by_cases h : ∀ i, angles s x i ∈ Icc (-π) π
  · have hab := cosine_product_le (Nat.succ_pos d) (angles s x) h
    have hs : ∑ i, angles s x i = s := by simp [angles, Fin.sum_univ_succ]
    simp only [hs, Nat.cast_succ] at hab
    rw [sliceKernel, slicePeak, Nat.mul_comm 2, pow_mul]
    simp_rw [cosineWindow_on (h _)]
    apply pow_le_pow_left₀ _ hab
    exact prod_nonneg (fun i _ ↦ (cosineWindow_on (h i)) ▸ cosineWindow_nonneg _)
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hz : (∏ j, cosineWindow (angles s x j)) = 0 :=
      Finset.prod_eq_zero (mem_univ i) (cosineWindow_off hi)
    rw [sliceKernel, hz, zero_pow two_ne_zero]
    exact peak_nonneg d s

private theorem angles_center (d : ℕ) (s : ℝ) (i : Fin (d+1)) :
    angles s (fun _ : Fin d ↦ s/(d+1)) i = s/(d+1) := by
  refine Fin.cases ?_ (fun _ ↦ rfl) i
  simp [angles]; field_simp; ring

/-- Attainment of the slice maximum at equal angles. -/
theorem sliceKernel_center (d : ℕ) (s : ℝ) (hs : |s| < (d+1)*π) :
    sliceKernel d s (fun _ ↦ s/(d+1)) = slicePeak d s := by
  have hD : 0 < (d:ℝ)+1 := by positivity
  have h₀ : s/(d+1) ∈ Icc (-π) π := by
    have h := abs_lt.mp hs
    constructor
    · rw [le_div_iff₀ hD]; nlinarith [h.1]
    · rw [div_le_iff₀ hD]; nlinarith [h.2]
  simp only [sliceKernel, angles_center, cosineWindow_on h₀, prod_const, card_univ,
    Fintype.card_fin, slicePeak, ← pow_mul]
  rw [Nat.mul_comm (d+1) 2, div_div, mul_comm ((d:ℝ)+1) 2]

/-- The normalized coordinate box for the last `d` Fourier angles. -/
def angleBox (d : ℕ) : Set (Fin d → ℝ) := Set.univ.pi (fun _ ↦ Icc (-π) π)

private theorem compact_box (d : ℕ) : IsCompact (angleBox d) := isCompact_univ_pi (fun _ ↦ isCompact_Icc)

private theorem center_interior (d : ℕ) (s : ℝ) (hs : |s| < (d+1)*π) :
    (fun _ : Fin d ↦ s/(d+1)) ∈ interior (angleBox d) := by
  have hD : 0 < (d:ℝ)+1 := by positivity
  let U := Set.univ.pi (fun _ : Fin d ↦ Ioo (-π) π)
  have hU : IsOpen U := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
  apply (interior_maximal (fun x hx i hi ↦ Ioo_subset_Icc_self (hx i hi) : U ⊆ angleBox d) hU)
  intro i _
  have ha := abs_lt.mp hs
  exact ⟨(lt_div_iff₀ hD).mpr (by nlinarith [ha.1]), (div_lt_iff₀ hD).mpr (by nlinarith [ha.2])⟩

/-- Normalized slice integral of the `r=d+1` cosine factors to the power `2n`. -/
def sliceIntegral (d : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  ((2*π)^d)⁻¹ * ∫ x in angleBox d, (sliceKernel d s x)^n

private theorem nth_root_const {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ a^((n:ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa only [Function.comp_def, Real.rpow_zero] using (Real.continuousAt_const_rpow (b := (0:ℝ)) ha.ne').tendsto.comp
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

private theorem sandwich_root {m : ℕ → ℝ} {A U : ℝ} (hA : 0 < A) (hU : 0 < U)
    (hm : ∀ n, 0 ≤ m n) (hhi : ∀ n, m n ≤ U*A^n)
    (hlo : ∀ b, 0 < b → b < A → ∃ L : ℝ, 0 < L ∧ ∀ n, L*b^n ≤ m n) :
    Tendsto (fun n : ℕ ↦ (m n)^((n:ℝ)⁻¹)) atTop (𝓝 A) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨b,hb,hbA⟩ := exists_between (max_lt ht hA)
    have hb0 := (le_max_right t 0).trans_lt hb
    obtain ⟨L,hL,hLb⟩ := hlo b hb0 hbA
    have H := (nth_root_const hL).mul_const b
    rw [one_mul] at H
    filter_upwards [H.eventually_const_lt ((le_max_left t 0).trans_lt hb), eventually_ne_atTop 0] with n hn hn0
    have H' := Real.rpow_le_rpow (mul_nonneg hL.le (pow_nonneg hb0.le n)) (hLb n) (by positivity : 0 ≤ (n:ℝ)⁻¹)
    rw [Real.mul_rpow hL.le (pow_nonneg hb0.le n), pow_rpow_inv_natCast hb0.le hn0] at H'
    exact hn.trans_le H'
  · intro t ht
    have H := (nth_root_const hU).mul_const A
    rw [one_mul] at H
    filter_upwards [H.eventually_lt_const ht, eventually_ne_atTop 0] with n hn hn0
    have H' := Real.rpow_le_rpow (hm n) (hhi n) (by positivity : 0 ≤ (n:ℝ)⁻¹)
    rw [Real.mul_rpow hU.le (pow_nonneg hA.le n), pow_rpow_inv_natCast hA.le hn0] at H'
    exact H'.trans_lt hn

private theorem peak_pos (d : ℕ) (s : ℝ) (hs : |s| < (d+1)*π) : 0 < slicePeak d s := by
  have hD : 0 < 2*((d:ℝ)+1) := by positivity
  have h := abs_lt.mp hs
  have hmem : s/(2*(d+1)) ∈ Ioo (-(π/2)) (π/2) := by
    exact ⟨(lt_div_iff₀ hD).mpr (by nlinarith [h.1]), (div_lt_iff₀ hD).mpr (by nlinarith [h.2])⟩
  exact pow_pos (mul_pos (by norm_num) (cos_pos_of_mem_Ioo hmem)) _

/-- The convolution-slice growth formula, for every angular sum in the interior. -/
theorem slice_root_limit (d : ℕ) (s : ℝ) (hs : |s| < (d+1)*π) :
    Tendsto (fun n : ℕ ↦ (sliceIntegral d s n)^((n:ℝ)⁻¹)) atTop (𝓝 (slicePeak d s)) := by
  let f := sliceKernel d s
  let S := angleBox d
  let c := ((2*π)^d)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hf : Continuous f := continuous_sliceKernel d s
  have hfn (x) : 0 ≤ f x := sq_nonneg _
  have hS : IsCompact S := compact_box d
  have hI (n : ℕ) : IntegrableOn (fun x ↦ f x^n) S := (hf.pow n).continuousOn.integrableOn_compact hS
  apply sandwich_root (U := c*(volume.real S+1)) (peak_pos d s hs) (mul_pos hc (by positivity))
  · intro n; exact mul_nonneg hc.le (setIntegral_nonneg hS.measurableSet (fun x _ ↦ pow_nonneg (hfn x) n))
  · intro n
    change c * (∫ x in S, f x^n) ≤ _
    have H := setIntegral_mono_on (hI n) (integrableOn_const (C := (slicePeak d s)^n) hS.measure_lt_top.ne)
      hS.measurableSet (fun x _ ↦ pow_le_pow_left₀ (hfn x) (sliceKernel_le d s x) n)
    rw [setIntegral_const, smul_eq_mul] at H
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr H), pow_nonneg (peak_nonneg d s) n,
      mul_nonneg hc.le (pow_nonneg (peak_nonneg d s) n)]
  · intro b hb hbA
    let V := interior S ∩ {x | b < f x}
    have hVo : IsOpen V := isOpen_interior.inter (isOpen_lt continuous_const hf)
    have hVS : V ⊆ S := fun _ hx ↦ interior_subset hx.1
    have hVn : V.Nonempty := ⟨_, center_interior d s hs, by
      change b < sliceKernel d s _
      rw [sliceKernel_center d s hs]
      exact hbA⟩
    have hVμ : 0 < volume.real V := ENNReal.toReal_pos (hVo.measure_pos volume hVn).ne'
      (lt_of_le_of_lt (measure_mono hVS) hS.measure_lt_top).ne
    refine ⟨c*volume.real V,mul_pos hc hVμ,fun n ↦ ?_⟩
    have H := setIntegral_mono_on (integrableOn_const (C := b^n) (lt_of_le_of_lt (measure_mono hVS) hS.measure_lt_top).ne)
      ((hI n).mono_set hVS) hVo.measurableSet (fun x hx ↦ pow_le_pow_left₀ hb.le (show b ≤ f x from hx.2.le) n)
    rw [setIntegral_const, smul_eq_mul] at H
    have H' := setIntegral_mono_set (hI n) (ae_of_all _ (fun x ↦ pow_nonneg (hfn x) n))
      (Filter.Eventually.of_forall hVS)
    change c*volume.real V*b^n ≤ c*(∫ x in S, f x^n)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (H.trans H') hc.le

private theorem sliceIntegral_nonneg (d : ℕ) (s : ℝ) (n : ℕ) : 0 ≤ sliceIntegral d s n := by
  unfold sliceIntegral
  exact mul_nonneg (by positivity) (setIntegral_nonneg (compact_box d).measurableSet
    (fun _ _ ↦ pow_nonneg (sq_nonneg _) n))

/-- The odd Fourier frequency represented by `h` in `r=d+1` variables. -/
def oddSlice (r h n : ℕ) : ℝ := sliceIntegral (r-1) ((2*h+1)*π) n

/-- Every odd Fourier slice has the corresponding alternating spectral value as its root limit. -/
theorem oddSlice_root_limit {r : ℕ} (hr : 2 ≤ r) (h : Fin (r/2)) :
    Tendsto (fun n : ℕ ↦ (oddSlice r h n)^((n:ℝ)⁻¹)) atTop (𝓝 (Spectra.alternatingValue r h)) := by
  have hR : ((r-1:ℕ):ℝ)+1 = r := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
  have hh := h.isLt
  have hlt : (2*(h:ℝ)+1) * π < (((r-1:ℕ):ℝ)+1)*π := by
    rw [hR]; apply mul_lt_mul_of_pos_right _ pi_pos; exact_mod_cast (by omega : 2*h.val+1 < r)
  have H := slice_root_limit (r-1) ((2*(h:ℝ)+1)*π) (by rw [abs_of_nonneg (by positivity)]; exact hlt)
  rw [slicePeak, hR, show r-1+1=r by omega, ← Spectra.alternatingValue_eq] at H
  exact H

/-- Every higher odd Fourier frequency is exponentially suppressed relative to the first. -/
theorem oddSlice_dominance {r : ℕ} (hr : 2 ≤ r) (j : Fin (r/2)) (hj : 0 < j.val) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ n : ℕ in atTop, oddSlice r j n / oddSlice r 0 n ≤ ρ^n := by
  let i : Fin (r/2) := ⟨0, by omega⟩
  let v := Spectra.alternatingValue r
  have hi : 0 < v i := Spectra.alternatingValue_pos r i
  have hj' : 0 < v j := Spectra.alternatingValue_pos r j
  have ht : v j < v i := Spectra.alternating_strictAnti r (show i < j from hj)
  obtain ⟨ρ,hρ,hρ1⟩ := exists_between ((div_lt_one hi).mpr ht)
  have hp := (div_pos hj' hi).trans hρ
  refine ⟨ρ,hp,hρ1,?_⟩
  have H := (oddSlice_root_limit hr j).div (oddSlice_root_limit hr i) hi.ne'
  filter_upwards [H.eventually_lt_const hρ, eventually_ne_atTop 0] with n hn hn0
  have hz (k : ℕ) : 0 ≤ oddSlice r k n := sliceIntegral_nonneg ..
  change (oddSlice r j n)^((n:ℝ)⁻¹) / (oddSlice r 0 n)^((n:ℝ)⁻¹) < ρ at hn
  rw [← Real.div_rpow (hz _) (hz _)] at hn
  have B := pow_le_pow_left₀ (rpow_nonneg (div_nonneg (hz _) (hz _)) _) hn.le n
  simpa only [rpow_inv_natCast_pow (div_nonneg (hz _) (hz _)) hn0] using B

/-- The ratio of a higher odd frequency to the first tends to zero. -/
theorem oddSlice_ratio_limit {r : ℕ} (hr : 2 ≤ r) (j : Fin (r/2)) (hj : 0 < j.val) :
    Tendsto (fun n ↦ oddSlice r j n / oddSlice r 0 n) atTop (𝓝 0) := by
  obtain ⟨ρ,hρ,hlt,H⟩ := oddSlice_dominance hr j hj
  exact squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (sliceIntegral_nonneg ..) (sliceIntegral_nonneg ..))
    H (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hlt)

/-- A normalized finite Fourier sum selects the value of its test function
at the first odd frequency. The weights may in particular be the individual
Taylor coefficients of the trigonometric factors in the periodization. -/
theorem weighted_oddSlice_limit {r : ℕ} (hr : 2 ≤ r) (w : Fin (r/2) → ℝ) :
    Tendsto (fun n : ℕ ↦ (∑ j, w j * oddSlice r j n) / (∑ j : Fin (r/2), oddSlice r j n))
      atTop (𝓝 (w ⟨0,by omega⟩)) := by
  let i : Fin (r/2) := ⟨0, by omega⟩
  let a := fun (j : Fin (r/2)) (n : ℕ) ↦ oddSlice r j n / oddSlice r 0 n
  have hn : ∀ᶠ n : ℕ in atTop, oddSlice r 0 n ≠ 0 := by
    have h := (oddSlice_root_limit hr i).eventually_const_lt (Spectra.alternatingValue_pos r i)
    filter_upwards [h,eventually_ne_atTop 0] with n hn hn0
    intro hz
    change 0 < (oddSlice r 0 n)^((n:ℝ)⁻¹) at hn
    rw [hz, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn0))] at hn
    exact lt_irrefl _ hn
  have hlim (j : Fin (r/2)) : Tendsto (a j) atTop (𝓝 (if j=i then 1 else 0)) := by
    by_cases hj : j=i
    · subst j
      rw [if_pos rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [hn] with n h
      exact (div_self h).symm
    · rw [if_neg hj]; exact oddSlice_ratio_limit hr j (by by_contra! h; exact hj (Fin.ext (by dsimp [i]; omega)))
  have hnum := tendsto_finsetSum univ (fun j _ ↦ (hlim j).const_mul (w j))
  have hden := tendsto_finsetSum univ (fun j _ ↦ hlim j)
  have Hnum : Tendsto (fun n ↦ ∑ j, w j * a j n) atTop (𝓝 (w i)) := by simpa [mul_ite] using hnum
  have Hden : Tendsto (fun n ↦ ∑ j, a j n) atTop (𝓝 1) := by simpa using hden
  have H := Hnum.div Hden (by norm_num : (1:ℝ) ≠ 0)
  rw [div_one] at H
  apply H.congr'
  filter_upwards [hn] with n hh
  change (∑ j, w j * (oddSlice r j n / oddSlice r 0 n)) / (∑ j : Fin (r/2), oddSlice r j n / oddSlice r 0 n) = _
  simp only [← mul_div_assoc, ← sum_div]
  field_simp

end
end BinomialPowerSums.FourierSlices
