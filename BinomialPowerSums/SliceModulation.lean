import BinomialPowerSums.SlicePoissonSupport

/-! # Modulated Fourier slices as full-space convolution integrals -/

namespace BinomialPowerSums.FourierSliceTransform

open Real Complex Finset Set MeasureTheory FourierSlices FourierBeta

noncomputable section

/-- One compact angular window with its Fourier phase. -/
def angularWave (n : ℕ) (w x : ℝ) : ℂ :=
  (cosineWindow x:ℂ)^(2*n) * phase w (x/(2*π))

private theorem prod_phase {d : ℕ} (w : ℝ) (a : Fin d → ℝ) :
    ∏ i, phase w (a i/(2*π)) = phase w ((∑ i, a i)/(2*π)) := by
  simp only [phase, ← Complex.exp_sum, Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  simp only [← mul_sum, ← sum_div]

private theorem prod_waves (d n : ℕ) (w s : ℝ) (x : Fin d → ℝ) :
    angularWave n w (2*π*s-∑ i, x i) * ∏ i, angularWave n w (x i) =
      ((sliceKernel d (2*π*s) x)^n:ℝ) * phase w s := by
  have H : ∑ i, angles (2*π*s) x i = 2*π*s := by simp [angles, Fin.sum_univ_succ]
  rw [← show (∏ i, angularWave n w (angles (2*π*s) x i)) =
    angularWave n w (2*π*s-∑ i, x i) * ∏ i, angularWave n w (x i) by
      simp [angles,Fin.prod_univ_succ]]
  simp only [angularWave, Finset.prod_mul_distrib, prod_phase, H, mul_div_cancel_left₀ s (by positivity : 2*π ≠ 0)]
  congr 1
  simp only [sliceKernel, Complex.ofReal_pow, Complex.ofReal_prod, ← pow_mul, Finset.prod_pow]

/-- The modulated, normalized slice density is an ordinary Lebesgue convolution
integral; each argument carries a single one-dimensional Fourier phase. -/
theorem sliceIntegral_phase_eq (d n : ℕ) (hn : 0 < n) (w s : ℝ) :
    (sliceIntegral d (2*π*s) n : ℂ)*phase w s =
      (((2*π)^d:ℝ):ℂ)⁻¹ * ∫ x : Fin d → ℝ,
        angularWave n w (2*π*s-∑ i, x i) * ∏ i, angularWave n w (x i) := by
  simp_rw [prod_waves]
  rw [sliceIntegral, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc,
    ← integral_complex_ofReal, ← integral_mul_const]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : sliceKernel d (2*π*s) x = 0 := by
    simp only [angleBox,Set.mem_pi,Set.mem_univ,true_implies] at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    have hw : cosineWindow (x i) = 0 := by
      rcases not_and_or.mp hi with h | h
      · have ht : x i < -π := lt_of_not_ge h
        simp [cosineWindow, min_eq_right (by linarith [pi_pos] : x i ≤ π),
          max_eq_left ht.le, neg_div]
      · have ht : π < x i := lt_of_not_ge h
        simp [cosineWindow,min_eq_left ht.le,max_eq_right (by linarith [pi_pos] : -π ≤ π)]
    rw [sliceKernel, Finset.prod_eq_zero (mem_univ i.succ)
      (show cosineWindow (angles (2*π*s) x i.succ) = 0 from hw),zero_pow two_ne_zero]
  simp [hz,zero_pow hn.ne']

end
end BinomialPowerSums.FourierSliceTransform
