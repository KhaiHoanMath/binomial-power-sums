import BinomialPowerSums.SignedFreedomLogConvolution
import BinomialPowerSums.SignedFreedomLogRecurrence

/-!
# The transform of a logarithmically weighted angular slice

On the interior of the support the logarithm of the product is a sum.
At any zero, both sides vanish by the positive power of the kernel.
The Fourier transform thus has one marked coefficient and ordinary
centered binomial coefficients at all other factors.
-/

namespace BinomialPowerSums.SignedFreedom.LogKernel

open FourierSlices FourierBeta FourierSliceTransform Real Complex Finset Set MeasureTheory
open scoped FourierTransform
noncomputable section

private theorem prod_phase {d : ℕ} (w : ℝ) (a : Fin d → ℝ) :
    ∏ i, phase w (a i/(2*π)) = phase w ((∑ i, a i)/(2*π)) := by
  simp only [phase, ← Complex.exp_sum, Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  simp only [← mul_sum, ← sum_div]

private theorem prod_waves (d n : ℕ) (w s : ℝ) (x : Fin d → ℝ) :
    (∏ i, angularWave n w (angles (2*π*s) x i)) =
      ((sliceKernel d (2*π*s) x)^n:ℝ) * phase w s := by
  have H : ∑ i, angles (2*π*s) x i = 2*π*s := by simp [angles, Fin.sum_univ_succ]
  simp only [angularWave, Finset.prod_mul_distrib, prod_phase, H,
    mul_div_cancel_left₀ s (by positivity : 2*π ≠ 0)]
  congr 1
  simp only [sliceKernel, Complex.ofReal_pow, Complex.ofReal_prod, ← pow_mul, Finset.prod_pow]

private theorem pick_at (d n : ℕ) (w s : ℝ) (x : Fin d → ℝ) (i : Fin (d+1)) :
    conv (pick n w i) (s,x) =
      ((sliceKernel d (2*π*s) x)^n:ℝ) * phase w s *
        Real.log (cosineWindow (angles (2*π*s) x i)) := by
  rw [← prod_waves]
  unfold conv
  have he (j : Fin (d+1)) :
      pick n w i j (angles (2*π*s) x j) =
        angularWave n w (angles (2*π*s) x j) *
          (if j=i then (Real.log (cosineWindow (angles (2*π*s) x j)):ℂ) else 1) := by
    by_cases hj : j=i <;> simp [pick,hj,logWave]
  dsimp only
  simp_rw [he]
  rw [prod_mul_distrib]
  simp

theorem sum_at (d n : ℕ) (hn : 0 < n) (w s : ℝ) (x : Fin d → ℝ) :
    2 * (∑ i : Fin (d+1), conv (pick n w i) (s,x)) =
      ((Real.log (sliceKernel d (2*π*s) x) * (sliceKernel d (2*π*s) x)^n:ℝ):ℂ) * phase w s := by
  simp_rw [pick_at]
  rw [← mul_sum]
  by_cases h : ∏ i, cosineWindow (angles (2*π*s) x i) = 0
  · simp [sliceKernel,h,hn.ne']
  have he : ∀ i ∈ (univ : Finset (Fin (d+1))), cosineWindow (angles (2*π*s) x i) ≠ 0 :=
    prod_ne_zero_iff.mp h
  rw [sliceKernel,Real.log_pow,Real.log_prod he]
  push_cast
  ring

private theorem density_phase (d n : ℕ) (hn : 0 < n) (w s : ℝ) :
    density d n s * phase w s =
      (((2*π)^d:ℝ):ℂ)⁻¹ * (2 * ∫ x : Fin d → ℝ, ∑ i : Fin (d+1), conv (pick n w i) (s,x)) := by
  rw [← integral_const_mul]
  simp_rw [sum_at d n hn]
  rw [density,moment,Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc,
    ← integral_complex_ofReal, ← integral_mul_const]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hi : ∃ i, x i ∉ Icc (-π) π := by
    by_contra! h
    exact hx (fun i _ ↦ h i)
  obtain ⟨i,hi⟩ := hi
  rw [sliceKernel,Finset.prod_eq_zero (mem_univ i.succ)
    (show cosineWindow (angles (2*π*s) x i.succ) = 0 from cosineWindow_off hi)]
  simp

theorem transform (d n : ℕ) (hn : 0 < n) (m : ℤ) :
    𝓕 (density d n) (m:ℝ) =
      2 * (d+1:ℂ) * ((∫ x, logWave n (0-m) x) / (2*π)) * kernel (2*n) ((n:ℤ)+m) 0 ^ d := by
  have hτ : 0 < 2*π := by positivity
  have ht (s : ℝ) :
      Complex.exp (↑(-2*π*s*(m:ℝ))*I) • density d n s =
      density d n s * phase (0-m) s := by
    simp only [smul_eq_mul, phase]
    rw [mul_comm]
    congr 2
    push_cast; ring
  let f (i : Fin (d+1)) := conv (pick n (0-m) i)
  have hi (i) (_ : i ∈ (univ : Finset (Fin (d+1)))) : Integrable (f i) :=
    (marked_convolution n hn (0-m) i).1
  have he : (∫ s, ∫ x, ∑ i, f i (s,x)) = ∑ i, ∫ z, f i z := by
    have hh : Integrable (fun z ↦ ∑ i, f i z) (volume.prod volume) :=
      integrable_finsetSum _ hi
    exact (integral_prod _ hh).symm.trans (integral_finsetSum _ hi)
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [ht, density_phase d n hn, integral_const_mul]
  rw [he]
  simp only [f,(marked_convolution n hn (0-m) _).2,Finset.sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← wave_integral hn m 0]
  push_cast
  rw [mul_pow]
  field_simp
  ring

end
end BinomialPowerSums.SignedFreedom.LogKernel
