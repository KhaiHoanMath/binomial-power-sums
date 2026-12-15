import BinomialPowerSums.SignedFreedomOddSlices
import BinomialPowerSums.FourierSliceTransform

/-!
# Centering an odd binomial row in the slice transform

The Fourier index is the integer `n + m` while the center of the row
is `n + 1/2`. Modulating the slice by the additional half turn restores
the binomial Fourier integral at the prescribed deformation parameter.
-/

namespace BinomialPowerSums.SignedFreedom.Odd

open FourierSlices FourierBeta FourierSliceTransform Real Complex Finset Set MeasureTheory
open scoped FourierTransform

noncomputable section

/-- One compact angular window with its Fourier phase. -/
private def wave (n : ℕ) (w x : ℝ) : ℂ :=
  (cosineWindow x:ℂ)^(2*n+1) * phase w (x/(2*π))

private theorem prod_phase {d : ℕ} (w : ℝ) (a : Fin d → ℝ) :
    ∏ i, phase w (a i/(2*π)) = phase w ((∑ i, a i)/(2*π)) := by
  simp only [phase, ← Complex.exp_sum, Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  simp only [← mul_sum, ← sum_div]

private theorem prod_waves (d n : ℕ) (w s : ℝ) (x : Fin d → ℝ) :
    wave n w (2*π*s-∑ i, x i) * ∏ i, wave n w (x i) =
      ((weight d (2*π*s) x * sliceKernel d (2*π*s) x ^ n:ℝ):ℂ) * phase w s := by
  have H : ∑ i, angles (2*π*s) x i = 2*π*s := by simp [angles, Fin.sum_univ_succ]
  rw [← show (∏ i, wave n w (angles (2*π*s) x i)) =
    wave n w (2*π*s-∑ i, x i) * ∏ i, wave n w (x i) by
      simp [angles,Fin.prod_univ_succ]]
  simp only [wave, Finset.prod_mul_distrib, prod_phase, H, mul_div_cancel_left₀ s (by positivity : 2*π ≠ 0)]
  congr 1
  rw [weight_eq, sliceKernel, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_prod, Finset.prod_pow, ← pow_mul, pow_succ, mul_comm]

/-- The modulated, normalized slice density is an ordinary Lebesgue convolution
integral. Each argument carries a single one-dimensional Fourier phase. -/
private theorem moment_phase (d n : ℕ) (w s : ℝ) :
    (moment d (2*π*s) n : ℂ)*phase w s =
      (((2*π)^d:ℝ):ℂ)⁻¹ * ∫ x : Fin d → ℝ,
        wave n w (2*π*s-∑ i, x i) * ∏ i, wave n w (x i) := by
  simp_rw [prod_waves]
  rw [moment, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc,
    ← integral_complex_ofReal, ← integral_mul_const]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx

  have hz : weight d (2*π*s) x = 0 := by
    have hi : ∃ i, x i ∉ Icc (-π) π := by
      by_contra! h
      exact hx (fun i _ ↦ h i)
    obtain ⟨i,hi⟩ := hi
    rw [weight_eq]
    exact Finset.prod_eq_zero (mem_univ i.succ)
      (show cosineWindow (angles (2*π*s) x i.succ) = 0 from cosineWindow_off hi)
  simp [hz]

private theorem wave_off (n : ℕ) (w x : ℝ) (hx : x ∉ Icc (-π) π) :
    wave n w x = 0 := by simp [wave, cosineWindow_off hx]

private theorem wave_continuous (n : ℕ) (w : ℝ) : Continuous (wave n w) := by
  unfold wave phase; fun_prop

private theorem wave_integrable (n : ℕ) (w : ℝ) : Integrable (wave n w) := by
  apply (wave_continuous n w).integrable_of_hasCompactSupport
  exact HasCompactSupport.intro' isCompact_Icc isClosed_Icc (wave_off n w)

/-- Modulation converts the polynomial binomial Fourier integrand into a
centered real cosine power on the integration interval. -/
private theorem kernel_centered (n : ℕ) (m : ℤ) (t : ℝ) :
    kernel (2*n+1) ((n:ℤ)+m) t =
      ∫ x in (-(1/2):ℝ)..(1/2), ((2*Real.cos (π*x):ℝ):ℂ)^(2*n+1)*phase (t+1/2-m) x := by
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
private theorem wave_integral (n : ℕ) (m : ℤ) (t : ℝ) :
    ((2*π:ℝ):ℂ) * kernel (2*n+1) ((n:ℤ)+m) t = ∫ x, wave n (t+1/2-m) x := by
  have hc : 0 < 2*π := by positivity
  have hw := intervalIntegral.integral_comp_mul_left (a := (-(1/2):ℝ)) (b := 1/2)
    (wave n (t+1/2-m)) hc.ne'
  have hw' : (∫ x in (-(1/2):ℝ)..(1/2), wave n (t+1/2-m) (2*π*x)) =
      kernel (2*n+1) ((n:ℤ)+m) t := by
    rw [kernel_centered]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-(1/2):ℝ)≤1/2)] at hx
    have hx' : 2*π*x ∈ Icc (-π) π := by
      constructor <;> nlinarith [hx.1,hx.2, mul_le_mul_of_nonneg_left hx.1 hc.le,
        mul_le_mul_of_nonneg_left hx.2 hc.le]
    simp [wave, cosineWindow_on hx', show 2*π*x/2 = π*x by ring,
      show 2*π*x/(2*π) = x by field_simp]
  rw [hw'] at hw
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-π) π) (wave_off n (t+1/2-m)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos])]
  rw [hw, show 2*π*(-(1/2):ℝ) = -π by ring, show 2*π*(1/2:ℝ) = π by ring]
  simp [Complex.real_smul, mul_assoc]

/-- The Fourier transform of the modulated normalized slice is the actual
centered binomial integral raised to the number of angular factors. -/
theorem transform (d n : ℕ) (t : ℝ) (m : ℤ) :
    𝓕 (density d n (t+1/2)) (m:ℝ) = kernel (2*n+1) ((n:ℤ)+m) t ^ (d+1) := by
  have hτ : 0 < 2*π := by positivity
  have hτC : ((2*π:ℝ):ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have ht (s : ℝ) :
      Complex.exp (↑(-2*π*s*(m:ℝ))*I) • density d n (t+1/2) s =
      density d n (t+1/2-(m:ℝ)) s := by
    simp only [density, smul_eq_mul, phase]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [ht, density, moment_phase, integral_const_mul,
    integral_slice_product d _ (wave_continuous n _) (wave_integrable n _) (2*π) hτ,
    ← wave_integral n m t]
  push_cast
  field_simp
  rw [mul_pow, pow_succ (2*(Real.pi:ℂ))]
  ring

end
end BinomialPowerSums.SignedFreedom.Odd
