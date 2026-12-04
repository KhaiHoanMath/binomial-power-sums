import BinomialPowerSums.FourierSlices
import BinomialPowerSums.FourierBeta
import Mathlib.Analysis.Fourier.PoissonSummation

/-! # Poisson summation at the half lattice for the Fourier slices -/

namespace BinomialPowerSums.FourierSlices

open Set Finset Filter MeasureTheory Real Asymptotics
open scoped FourierTransform

noncomputable section

private theorem cosineWindow_zero_of_le_abs {x : ℝ} (h : π ≤ |x|) : cosineWindow x = 0 := by
  rcases le_abs.mp h with h | h
  · simp [cosineWindow, min_eq_left h, max_eq_right (by linarith [pi_pos] : -π ≤ π)]
  · have hx : x ≤ -π := by linarith
    simp [cosineWindow, min_eq_right (by linarith [pi_pos] : x ≤ π), max_eq_left hx, neg_div]

/-- A Fourier slice vanishes on and beyond the two boundary hyperplanes. -/
theorem sliceIntegral_eq_zero_of_le_abs (d n : ℕ) (hn : 0 < n) (s : ℝ)
    (hs : ((d:ℝ)+1)*π ≤ |s|) : sliceIntegral d s n = 0 := by
  have hz (x : Fin d → ℝ) : sliceKernel d s x = 0 := by
    have he : ∃ i, π ≤ |angles s x i| := by
      by_contra! h
      have H := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (d+1))))
        univ_nonempty (g := fun _ => π) (fun i _ ↦ h i)
      have ht := Finset.abs_sum_le_sum_abs (angles s x) univ
      have ha : ∑ i, angles s x i = s := by simp [angles, Fin.sum_univ_succ]
      rw [ha] at ht
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at H
      linarith
    obtain ⟨i,hi⟩ := he
    rw [sliceKernel, Finset.prod_eq_zero (mem_univ i) (cosineWindow_zero_of_le_abs hi), zero_pow two_ne_zero]
  simp [sliceIntegral, hz, zero_pow hn.ne']

/-- Continuous dependence of the convolution slice integral on its total angle. -/
@[fun_prop] theorem continuous_sliceIntegral (d n : ℕ) : Continuous (fun s => sliceIntegral d s n) := by
  unfold sliceIntegral
  apply continuous_const.mul
  apply continuous_parametric_integral_of_continuous (s := angleBox d) _ (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  change Continuous (fun p : ℝ × (Fin d → ℝ) ↦ (sliceKernel d p.1 p.2)^n)
  apply Continuous.pow _ n
  unfold sliceKernel
  apply Continuous.pow _ 2
  apply continuous_finsetProd
  intro i _
  apply continuous_cosineWindow.comp
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change Continuous (fun p : ℝ × (Fin d → ℝ) ↦ p.1 - ∑ j, p.2 j); fun_prop
  · change Continuous (fun p : ℝ × (Fin d → ℝ) ↦ p.2 j); fun_prop

/-- The angular slice in turns, modulated by the deformation parameter. -/
def sliceDensity (d n : ℕ) (t s : ℝ) : ℂ :=
  (sliceIntegral d (2*π*s) n : ℂ) * FourierBeta.phase t s

@[fun_prop] theorem continuous_sliceDensity (d n : ℕ) (t : ℝ) :
    Continuous (sliceDensity d n t) := by unfold sliceDensity FourierBeta.phase; fun_prop

theorem compactSupport_sliceDensity (d n : ℕ) (hn : 0 < n) (t : ℝ) :
    HasCompactSupport (sliceDensity d n t) := by
  refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-((d:ℝ)+1)) ((d:ℝ)+1))
    isCompact_Icc ?_
  intro s hs
  by_contra h
  have hh : (d:ℝ)+1 ≤ |s| := by
    by_contra! h'
    exact h ⟨(abs_lt.mp h').1.le, (abs_lt.mp h').2.le⟩
  have hz : ((d:ℝ)+1)*π ≤ |2*π*s| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
    nlinarith [mul_le_mul_of_nonneg_right hh pi_pos.le, mul_nonneg (abs_nonneg s) pi_pos.le]
  exact hs (by simp [sliceDensity,sliceIntegral_eq_zero_of_le_abs d n hn _ hz])

private theorem fourier_half (m : ℤ) : fourier m ((1/2:ℝ) : UnitAddCircle) = (-1:ℂ)^m := by
  rw [fourier_coe_apply]
  push_cast
  rw [show 2*(π:ℂ)*Complex.I*m*(1/2)/1 = m * (π*Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Poisson summation on the shifted lattice. At a half turn the Fourier
characters are exactly the alternating integer signs. -/
theorem poisson_sliceDensity (d n : ℕ) (hn : 0 < n) (t : ℝ)
    (h : Summable (fun m : ℤ ↦ 𝓕 (sliceDensity d n t) m)) :
    (∑' k : ℤ, sliceDensity d n t (1/2+k)) =
      ∑' m : ℤ, (-1:ℂ)^m * 𝓕 (sliceDensity d n t) m := by
  have hdec : sliceDensity d n t =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-(2:ℝ))) :=
    (isBigO_zero _ _).congr' ((hasCompactSupport_iff_eventuallyEq.mp
      (compactSupport_sliceDensity d n hn t)).symm.filter_mono cocompact_le_coclosedCompact) .rfl
  have H := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (continuous_sliceDensity d n t) (b := 2) (by norm_num) hdec h (1/2)
  simpa only [fourier_half, mul_comm] using H

end
end BinomialPowerSums.FourierSlices
