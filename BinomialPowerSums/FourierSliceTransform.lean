import BinomialPowerSums.FourierBeta
import BinomialPowerSums.SliceModulation
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Fourier transform of the normalized angular slices -/

namespace BinomialPowerSums.FourierSliceTransform

open FourierBeta FourierSlices Real Complex Finset Set MeasureTheory
open scoped FourierTransform

noncomputable section

private theorem scaled_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) :
    (∫ s : ℝ, f (a*s-b)) = |a⁻¹| • ∫ s, f s := by
  exact (Measure.integral_comp_mul_left (fun z ↦ f (z-b)) a).trans
    (by rw [integral_sub_right_eq_self])

/-- Integrating over every angular sum separates a product of one-variable
factors. The scaling constant is the Jacobian of the sum coordinate. -/
theorem integral_slice_product (d : ℕ) (f : ℝ → ℂ) (hc : Continuous f)
    (hf : Integrable f) (a : ℝ) (ha : 0 < a) :
    (∫ s : ℝ, ∫ x : Fin d → ℝ, f (a*s-∑ i, x i) * ∏ i, f (x i)) =
      ((a⁻¹:ℝ):ℂ) * (∫ x, f x)^(d+1) := by
  let F := fun (s : ℝ) (x : Fin d → ℝ) ↦ f (a*s-∑ i, x i) * ∏ i, f (x i)
  have hFC : Continuous (Function.uncurry F) := by
    dsimp [Function.uncurry, F]; fun_prop
  have hI : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff' hFC.aestronglyMeasurable).mpr
    constructor
    · apply Filter.Eventually.of_forall
      intro x
      change Integrable (fun s : ℝ ↦ f (a*s-∑ i, x i) * ∏ i, f (x i))
      have hx := hf.comp_sub_right (∑ i : Fin d, x i)
      exact (hx.comp_mul_left' ha.ne').mul_const _
    · change Integrable (fun x : Fin d → ℝ ↦ ∫ s : ℝ, ‖f (a*s-∑ i, x i) * ∏ i, f (x i)‖)
      simp_rw [norm_mul, integral_mul_const, scaled_shift (fun u ↦ ‖f u‖)]
      exact (Integrable.fintype_prod (fun _ : Fin d ↦ hf)).norm.const_mul _
  change (∫ s, ∫ x, F s x) = _
  rw [integral_integral_swap hI]
  simp only [F, integral_mul_const, scaled_shift, abs_of_pos (inv_pos.mpr ha),
    Complex.real_smul, integral_const_mul, integral_fintype_prod_volume_eq_pow, Fintype.card_fin, pow_succ]
  ring

private theorem wave_off {n : ℕ} (hn : 0<n) (w x : ℝ) (hx : x ∉ Icc (-π) π) :
    angularWave n w x = 0 := by simp [angularWave, cosineWindow_off hx, hn.ne']

private theorem wave_continuous (n : ℕ) (w : ℝ) : Continuous (angularWave n w) := by
  unfold angularWave phase; fun_prop

private theorem wave_integrable {n : ℕ} (hn : 0<n) (w : ℝ) : Integrable (angularWave n w) := by
  apply (wave_continuous n w).integrable_of_hasCompactSupport
  exact HasCompactSupport.intro' isCompact_Icc isClosed_Icc (wave_off hn w)

/-- Modulation converts the polynomial binomial Fourier integrand into a
centered real cosine power on the integration interval. -/
theorem kernel_centered (n : ℕ) (m : ℤ) (t : ℝ) :
    kernel (2*n) ((n:ℤ)+m) t =
      ∫ x in (-(1/2):ℝ)..(1/2), ((2*Real.cos (π*x):ℝ):ℂ)^(2*n)*phase (t-m) x := by
  unfold kernel
  apply intervalIntegral.integral_congr
  intro x _
  have hz : 1 + phase 1 x = ((2*Real.cos (π*x):ℝ):ℂ) * Complex.exp ((↑(π*x):ℂ)*I) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat, Complex.two_cos, add_mul,
      ← Complex.exp_add, ← Complex.exp_add]
    unfold phase
    rw [show -(↑(π*x):ℂ)*I + ↑(π*x)*I = 0 by ring, Complex.exp_zero, add_comm]
    congr 2
    push_cast; ring
  dsimp only
  rw [hz, mul_pow, mul_assoc, ← Complex.exp_nat_mul]
  congr 1
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- The single angular integral equals the centered binomial Fourier
coefficient with the radian-to-turn normalization. -/
theorem wave_integral {n : ℕ} (hn : 0 < n) (m : ℤ) (t : ℝ) :
    ((2*π:ℝ):ℂ) * kernel (2*n) ((n:ℤ)+m) t = ∫ x, angularWave n (t-m) x := by
  have hc : 0 < 2*π := by positivity
  have hw := intervalIntegral.integral_comp_mul_left (a := (-(1/2):ℝ)) (b := 1/2)
    (angularWave n (t-m)) hc.ne'
  have hw' : (∫ x in (-(1/2):ℝ)..(1/2), angularWave n (t-m) (2*π*x)) =
      kernel (2*n) ((n:ℤ)+m) t := by
    rw [kernel_centered]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-(1/2):ℝ)≤1/2)] at hx
    have hx' : 2*π*x ∈ Icc (-π) π := by
      constructor <;> nlinarith [hx.1,hx.2, mul_le_mul_of_nonneg_left hx.1 hc.le,
        mul_le_mul_of_nonneg_left hx.2 hc.le]
    simp [angularWave, cosineWindow_on hx', show 2*π*x/2 = π*x by ring,
      show 2*π*x/(2*π) = x by field_simp]
  rw [hw'] at hw
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-π) π) (wave_off hn (t-m)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos])]
  rw [hw, show 2*π*(-(1/2):ℝ) = -π by ring, show 2*π*(1/2:ℝ) = π by ring]
  simp [Complex.real_smul, mul_assoc]

/-- The Fourier transform of the modulated normalized slice is the actual
centered binomial integral raised to the number of angular factors. -/
theorem fourier_sliceDensity (d n : ℕ) (hn : 0<n) (t : ℝ) (m : ℤ) :
    𝓕 (sliceDensity d n t) (m:ℝ) = kernel (2*n) ((n:ℤ)+m) t ^ (d+1) := by
  have hτ : 0 < 2*π := by positivity
  have hτC : ((2*π:ℝ):ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have ht (s : ℝ) :
      Complex.exp (↑(-2*π*s*(m:ℝ))*I) • sliceDensity d n t s =
      sliceDensity d n (t-(m:ℝ)) s := by
    simp only [sliceDensity, smul_eq_mul, phase]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [ht, sliceDensity, sliceIntegral_phase_eq d n hn, integral_const_mul,
    integral_slice_product d _ (wave_continuous n _) (wave_integrable hn _) (2*π) hτ,
    ← wave_integral hn m t]
  push_cast
  field_simp
  rw [mul_pow, pow_succ (2*(Real.pi:ℂ))]
  ring

end
end BinomialPowerSums.FourierSliceTransform
