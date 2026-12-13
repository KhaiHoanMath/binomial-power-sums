import BinomialPowerSums.NegativeKernel
import BinomialPowerSums.NegativeStrip
import BinomialPowerSums.NegativeDecay
import BinomialPowerSums.NegativeRemovable
import Mathlib.Algebra.Polynomial.Taylor

/-! # Translating the vertical contour for the negative-row argument

If the zeros of a polynomial cancel all poles in a strip, its integrals
on the two vertical lines agree. The removable extension can affect the
integrands on each line only at height zero. Two applications annihilate
polynomial differences and center the rising products.
-/

namespace BinomialPowerSums.NegativeKernel

open Polynomial MeasureTheory Filter RationalCertificate
open scoped Real
noncomputable section

private theorem line_ae {P : ℚ[X]} {c l : ℕ} {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, z.im ≠ 0 → f z = integrand P c l z) (a : ℝ) :
    (fun y : ℝ ↦ f (a + y * Complex.I)) =ᵐ[volume]
      (fun y : ℝ ↦ integrand P c l (a + y * Complex.I)) := by
  filter_upwards [volume.ae_ne (0:ℝ)] with y hy
  exact hf _ (by simpa using hy)

private theorem strip_estimates {P : ℚ[X]} {c l : ℕ} {f : ℂ → ℂ} (hc : c < l)
    (hf : ∀ z : ℂ, z.im ≠ 0 → f z = integrand P c l z) (a b : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ x ∈ Set.Icc a b, ‖f ((x:ℂ) + y * Complex.I)‖ ≤ 1/y^2 ∧
      ‖f ((x:ℂ) - y * Complex.I)‖ ≤ 1/y^2 := by
  filter_upwards [decay P c l hc a b, eventually_gt_atTop (0:ℝ)] with y hy hpos
  intro x hx
  rw [hf _ (by simpa using hpos.ne'), hf _ (by simpa using hpos.ne')]
  exact hy x hx

private theorem line_integrable {P : ℚ[X]} {c l : ℕ} {f : ℂ → ℂ} (hc : c < l)
    (hf : ∀ z : ℂ, z.im ≠ 0 → f z = integrand P c l z) (a : ℝ)
    (hd : ∀ z : ℂ, z.re = a → DifferentiableAt ℂ f z) :
    Integrable (fun y : ℝ ↦ f (a + y * Complex.I)) := by
  exact integrable_of_decay f a hd ((strip_estimates hc hf a a).mono
    fun _ hy ↦ hy a ⟨le_rfl,le_rfl⟩)

theorem integrable_left (P : ℚ[X]) (c l : ℕ) (hc : c < l) :
    Integrable (fun y : ℝ ↦ integrand P c l (((-1/2:ℝ):ℂ) + y * Complex.I)) := by
  obtain ⟨f,hd,hf⟩ := remove P c l (-1/2) (-1/2) (by
    intro k hk
    have h : (k:ℝ) = -1/2 := le_antisymm hk.2 hk.1
    have he : 2 * (k:ℝ) = -1 := by linarith
    have hi : 2 * k = -1 := by exact_mod_cast he
    omega)
  exact (line_integrable hc hf _ (fun z hz ↦ hd z ⟨hz.ge,hz.le⟩)).congr (line_ae hf _)

/-- All enclosed integral zeros of sine are canceled, including any
zero lying on an endpoint line. -/
theorem shift (P : ℚ[X]) (c l : ℕ) (hc : c < l) (a b : ℝ) (hab : a ≤ b)
    (hp : ∀ k : ℤ, (k:ℝ) ∈ Set.Icc a b → (X - C (k:ℚ)) ^ l ∣ P) :
    vertical P c l a = vertical P c l b := by
  obtain ⟨f,hd,hf⟩ := remove P c l a b hp
  have hi := line_integrable hc hf a (fun z hz ↦ hd z ⟨hz.ge, hz.le.trans hab⟩)
  have hj := line_integrable hc hf b (fun z hz ↦ hd z ⟨hab.trans hz.ge, hz.le⟩)
  exact (integral_congr_ae (line_ae hf a)).symm.trans
    ((shift_strip f a b hab hd hi hj (strip_estimates hc hf a b)).trans
      (integral_congr_ae (line_ae hf b)))


theorem rising_center (r h c l : ℕ) (hc : c < l) (hl : l ≤ r) :
    vertical (risingRows r h) c l (-1/2) =
      vertical (risingRows r h) c l (-((h:ℝ)+1)/2) :=
  (shift _ _ _ hc _ _ (by linarith [Nat.cast_nonneg (α:=ℝ) h]) (rising_dvd r h l hl)).symm

theorem kernel_step (c l : ℕ) (z : ℂ) :
    kernel c l (z+1) = (-1:ℂ)^(l+c) * kernel c l z := by
  rw [kernel, kernel, mul_add, mul_one, Complex.cos_add_pi, Complex.sin_add_pi,
    neg_pow, neg_pow (Complex.sin _), pow_add, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  rw [← inv_pow, inv_neg, inv_one]
  ring

theorem difference_zero (W : ℚ[X]) (c l : ℕ) (hc : c < l) (hw : X^l ∣ W)
    (η : ℚ) (hη : η = (-1:ℚ)^(l+c)) :
    vertical (C η * taylor 1 W - W) c l (-1/2) = 0 := by
  have h := shift W c l hc (-1/2) (1/2) (by norm_num) (by
    intro k hk
    have hk₁ : (-1:ℝ) ≤ 2*k := by linarith [hk.1]
    have hk₂ : 2*(k:ℝ) ≤ 1 := by linarith [hk.2]
    have ht : (-1:ℤ) ≤ 2*k := by exact_mod_cast hk₁
    have ht' : 2*k ≤ 1 := by exact_mod_cast hk₂
    have : k = 0 := by omega
    simpa [this] using hw)
  have hs (y : ℝ) :
      integrand (C η * taylor 1 W) c l (((-1/2:ℝ):ℂ) + y * Complex.I) =
      integrand W c l (((1/2:ℝ):ℂ) + y * Complex.I) := by
    rw [show ((1/2:ℝ):ℂ) + y * Complex.I = (((-1/2:ℝ):ℂ) + y * Complex.I) + 1 by
      push_cast; ring]
    simp only [integrand, taylor_apply, map_mul, aeval_comp, map_add, aeval_X,
      map_one, kernel_step, hη, map_pow, map_neg]
    ring
  unfold vertical
  simp only [integrand, map_sub, sub_mul]
  refine (integral_sub (integrable_left (C η * taylor 1 W) c l hc) (integrable_left W c l hc)).trans ?_
  change vertical (C η * taylor 1 W) c l (-1/2) - vertical W c l (-1/2) = _
  exact sub_eq_zero.mpr ((integral_congr_ae (Eventually.of_forall hs)).trans h.symm)

theorem combination {ι : Type} [Fintype ι] (a : ι → ℚ) (P : ι → ℚ[X]) (c l : ℕ)
    (hc : c < l) :
    vertical (∑ i, C (a i) * P i) c l (-1/2) =
      ∑ i, (a i:ℂ) * vertical (P i) c l (-1/2) := by
  unfold vertical
  simp only [integrand, map_sum, map_mul, aeval_C, Finset.sum_mul, mul_assoc,
    eq_ratCast]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro i _
    exact (integrable_left (P i) c l hc).const_mul (a i : ℂ)

end
end BinomialPowerSums.NegativeKernel
