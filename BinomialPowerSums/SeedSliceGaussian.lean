import Mathlib.Analysis.Real.Pi.Bounds
import BinomialPowerSums.FourierSlices
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! # A Gaussian majorant for every Fourier slice

The derivative of tan is at least one on the central interval. Hence
log cos has second derivative at most −1. In a slice of fixed sum the
linear terms of the tangent inequalities cancel. Integrating the
remaining Gaussian gives a bound of order n^(-(r-1)/2).
-/
namespace BinomialPowerSums.LucasRelations
open Real Finset FourierSlices MeasureTheory Set
noncomputable section
set_option maxHeartbeats 250000

abbrev arc := Set.Ioo (-(π/2)) (π/2)

private lemma slope_mono : MonotoneOn (fun x : ℝ => tan x - x) arc := by
  have hd (x : ℝ) (hx : x ∈ arc) :
      HasDerivAt (fun x : ℝ => tan x - x) (1 / cos x ^ 2 - 1) x :=
    (hasDerivAt_tan (cos_pos_of_mem_Ioo hx).ne').sub (hasDerivAt_id' x)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo ..)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (f' := fun x => 1 / cos x ^ 2 - 1)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  apply sub_nonneg.mpr
  apply (one_le_div (by have := cos_pos_of_mem_Ioo (interior_subset hx); positivity)).mpr
  nlinarith [sin_sq_add_cos_sq x, sq_nonneg (sin x)]

private lemma tangent {x a : ℝ} (hx : x ∈ arc) (ha : a ∈ arc) :
    cos x ≤ cos a * exp (-tan a * (x-a) - (x-a)^2 / 2) := by
  let g (u : ℝ) := log (cos u) + tan a * (u-a) + (u-a)^2/2
  let d (u : ℝ) := tan a - a - (tan u - u)
  have hd (u : ℝ) (hu : u ∈ arc) : HasDerivAt g (d u) u := by
    have hh := (hasDerivAt_id' u).sub_const a
    have he := (((hasDerivAt_cos u).log (cos_pos_of_mem_Ioo hu).ne').add
      (hh.const_mul (tan a))).add ((hh.pow 2).div_const 2)
    convert! he using 1
    simp only [d, tan_eq_sin_div_cos, Nat.cast_ofNat, neg_div]
    ring
  have hm : g x ≤ g a := by
    rcases le_total x a with h|h
    · have hs : Icc x a ⊆ arc := Icc_subset_Ioo hx.1 ha.2
      have H : MonotoneOn g (Icc x a) := monotoneOn_of_hasDerivWithinAt_nonneg
        (convex_Icc ..) (fun u hu => (hd u (hs hu)).continuousAt.continuousWithinAt)
        (f' := d) (fun u hu => (hd u (hs (interior_subset hu))).hasDerivWithinAt)
        (fun u hu => sub_nonneg.mpr (slope_mono (hs (interior_subset hu)) ha
          (interior_subset hu).2))
      exact H (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    · have hs : Icc a x ⊆ arc := Icc_subset_Ioo ha.1 hx.2
      have H : AntitoneOn g (Icc a x) := antitoneOn_of_hasDerivWithinAt_nonpos
        (convex_Icc ..) (fun u hu => (hd u (hs hu)).continuousAt.continuousWithinAt)
        (f' := d) (fun u hu => (hd u (hs (interior_subset hu))).hasDerivWithinAt)
        (fun u hu => sub_nonpos.mpr (slope_mono ha (hs (interior_subset hu))
          (interior_subset hu).1))
      exact H (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  have h : log (cos x) ≤ log (cos a) + (-tan a * (x-a) - (x-a)^2/2) := by
    dsimp [g] at hm
    linarith
  simpa only [exp_add, exp_log (cos_pos_of_mem_Ioo hx), exp_log (cos_pos_of_mem_Ioo ha)]
    using exp_le_exp.mpr h

private lemma window_bound {b : ℝ} (hb : b/2 ∈ arc) (x : ℝ) :
    (cosineWindow x)^2 ≤ (2*cos (b/2))^2 *
      exp (-tan (b/2) * (x-b) - (x-b)^2/4) := by
  by_cases h : x ∈ Set.Icc (-π) π
  · rw [cosineWindow_on h]
    rcases h.1.eq_or_lt with e|l
    · subst x
      rw [neg_div,cos_neg,cos_pi_div_two,mul_zero,zero_pow two_ne_zero]
      positivity
    rcases h.2.eq_or_lt with e|u
    · subst x
      rw [cos_pi_div_two,mul_zero,zero_pow two_ne_zero]
      positivity
    have hx : x/2 ∈ arc := ⟨by linarith,by linarith⟩
    have := cos_pos_of_mem_Ioo hx
    have he := pow_le_pow_left₀ (show 0 ≤ 2*cos (x/2) by positivity)
      (mul_le_mul_of_nonneg_left (tangent hx hb) (by norm_num : (0:ℝ) ≤ 2)) 2
    rw [← mul_assoc, mul_pow (2*cos (b/2)), ← exp_nat_mul] at he
    convert! he using 3
    push_cast
    ring
  · rw [cosineWindow_off h,zero_pow two_ne_zero]
    positivity

private lemma kernel_bound {d : ℕ} {s b : ℝ} (hb : b/2 ∈ arc)
    (hs : ((d:ℝ)+1)*b = s) (x : Fin d → ℝ) (n : ℕ) :
    sliceKernel d s x ^ n ≤ ((2*cos (b/2))^(2*(d+1)))^n *
      ∏ i, exp (-((n:ℝ)/4) * (x i-b)^2) := by
  let t := angles s x
  have ht : ∑ i, (t i - b) = 0 := by
    rw [sum_sub_distrib,show ∑ i, t i = s by simp [t,angles,Fin.sum_univ_succ]]
    simp [← hs]
  have h := Finset.prod_le_prod (s := univ)
    (fun i _ => sq_nonneg (cosineWindow (t i))) (fun i _ => window_bound hb (t i))
  rw [prod_mul_distrib, Finset.prod_pow, prod_const,card_univ,Fintype.card_fin, ← exp_sum,
    sum_sub_distrib, ← mul_sum, ht, mul_zero, zero_sub, ← pow_mul] at h
  have h' := pow_le_pow_left₀ (sq_nonneg _) h n
  rw [mul_pow, ← exp_nat_mul] at h'
  refine h'.trans ?_
  rw [← exp_sum]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by have := cos_pos_of_mem_Ioo hb; positivity)
  rw [Fin.sum_univ_succ, ← mul_sum, ← Finset.sum_div]
  change (n:ℝ) * -((t 0-b)^2 / 4 + (∑ i, (x i - b)^2)/4) ≤ _
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (t 0-b))]

private lemma gaussian_mass (b : ℝ) (d n : ℕ) :
    (∫ x : Fin d → ℝ, ∏ i, exp (-((n:ℝ)/4) * (x i - b)^2)) =
      (√(π / ((n:ℝ)/4))) ^ d := by
  rw [integral_fintype_prod_volume_eq_pow (ι := Fin d)
    (fun x : ℝ => exp (-((n:ℝ)/4) * (x-b)^2)), Fintype.card_fin]
  rw [integral_sub_right_eq_self (fun x : ℝ => exp (-((n:ℝ)/4) * x^2)),integral_gaussian]

lemma slice_gaussian {d : ℕ} {s b : ℝ} (hb : b/2 ∈ arc)
    (hs : ((d:ℝ)+1)*b = s) (n : ℕ) (hn : 0 < n) :
    sliceIntegral d s n ≤ ((2*cos (b/2))^(2*(d+1)))^n *
      (√(π / ((n:ℝ)/4)) / (2*π))^d := by
  let g (x : Fin d → ℝ) := ∏ i, exp (-((n:ℝ)/4) * (x i-b)^2)
  have hg : Integrable g := by
    by_contra h
    have he := integral_undef h
    dsimp [g] at he
    rw [gaussian_mass b d n] at he
    exact (by positivity : 0 < (√(π / ((n:ℝ)/4))) ^ d).ne' he
  let m := ((2*cos (b/2))^(2*(d+1)))^n
  have hm : 0 ≤ m := by have := cos_pos_of_mem_Ioo hb; unfold m; positivity
  have he : (∫ x in angleBox d, (sliceKernel d s x)^n) ≤ ∫ x, m * g x := by
    refine le_trans (b := ∫ x in angleBox d, m * g x) ?_
      (setIntegral_le_integral (hg.const_mul m) (Filter.Eventually.of_forall
        (fun x => mul_nonneg hm (prod_nonneg (fun _ _ => (exp_pos _).le)))))
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall
      (fun x => pow_nonneg (sq_nonneg _) _)) (hg.const_mul m).integrableOn
    exact Filter.Eventually.of_forall (fun x => kernel_bound hb hs x n)
  rw [integral_const_mul] at he
  dsimp only [g,m] at he
  rw [gaussian_mass b d n] at he
  unfold sliceIntegral
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((2*π)^d)⁻¹)).trans_eq
  rw [div_pow, div_eq_mul_inv]
  ring

lemma width_factor {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) :
    (√(π / ((n:ℝ)/4)) / (2*π))^d ≤ 1 / ((n:ℝ)+1) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let w := √(π / ((n:ℝ)/4)) / (2*π)
  have hw : w^2 ≤ 1 / ((n:ℝ)+1) := by
    unfold w
    rw [div_pow,sq_sqrt (by positivity)]
    have h : (n:ℝ) + 1 ≤ π * (n:ℝ) := by nlinarith [Real.pi_gt_three]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h Real.pi_pos.le]
  have h₁ : w ≤ 1 := by
    have h₂ : w^2 ≤ 1 := hw.trans ((div_le_one (by positivity)).mpr (by linarith))
    nlinarith
  exact (pow_le_pow_of_le_one (by unfold w; positivity) h₁ hd).trans hw

end
end BinomialPowerSums.LucasRelations
