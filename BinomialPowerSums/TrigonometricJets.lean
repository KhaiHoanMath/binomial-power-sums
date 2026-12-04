import BinomialPowerSums.FourierJets
import BinomialPowerSums.AperyConstants

/-! # The trigonometric Taylor series in the Fourier representation -/

namespace BinomialPowerSums.FourierJets

open Finset PowerSeries FourierTaylor
open scoped Topology

noncomputable section

/-- Real rescaling of a rational formal series viewed over the complex numbers. -/
def scaled (c : ℝ) : PowerSeries ℚ →+* PowerSeries ℂ :=
  (rescale (c:ℂ)).comp (PowerSeries.map (Rat.castHom ℂ))

theorem coeff_scaled (c : ℝ) (F : PowerSeries ℚ) (d : ℕ) :
    PowerSeries.coeff d (scaled c F) = (c:ℂ)^d*((PowerSeries.coeff d F : ℚ) : ℂ) := by
  simp [scaled,coeff_rescale]

private theorem iterated_ofReal (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) (d : ℕ) :
    iteratedDeriv d (fun t : ℝ => (f t : ℂ)) = fun t => ((iteratedDeriv d f t : ℝ) : ℂ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,ih]
    funext t
    exact ((hf.differentiable_iteratedDeriv d (by simp)).differentiableAt.hasDerivAt.ofReal_comp).deriv

theorem jet_cos (c : ℝ) :
    jet (fun t : ℝ => (Real.cos (c*t):ℂ)) = scaled c AperyConstants.cosine := by
  ext d
  rw [coeff_jet,coeff_scaled,iterated_ofReal _ (by fun_prop),
    iteratedDeriv_comp_const_mul (by fun_prop) c]
  simp only [mul_zero, AperyConstants.cosine,coeff_mk]
  rcases Nat.even_or_odd' d with ⟨a,rfl|rfl⟩
  · simp [mul_div_assoc]
  · simp

theorem jet_sinc_pi :
    jet (fun t : ℝ => (Real.sinc (Real.pi*t):ℂ)) = scaled Real.pi AperyConstants.sinc := by
  have heq : (fun t : ℝ => (t:ℂ)*(Real.sinc (Real.pi*t):ℂ)) =
      fun t : ℝ => (Real.pi:ℂ)⁻¹*(Real.sin (Real.pi*t):ℂ) := by
    funext t
    by_cases h : t=0
    · simp [h]
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h)]
    push_cast
    have ht : (t:ℂ) ≠ 0 := by exact_mod_cast h
    field_simp
  have hh := congrArg jet heq
  rw [jet_mul (show ContDiffAt ℝ ⊤ (fun t : ℝ => (t:ℂ)) 0 from Complex.ofRealCLM.contDiff.contDiffAt)
    smooth_sinc_pi,jet_ofReal,jet_const_mul] at hh
  ext d
  have h := congrArg (PowerSeries.coeff (d+1)) hh
  rw [coeff_succ_X_mul,coeff_C_mul,coeff_jet (fun t : ℝ => (Real.sin (Real.pi*t):ℂ)),iterated_ofReal _ (by fun_prop),
    iteratedDeriv_comp_const_mul (by fun_prop) Real.pi] at h
  rw [h,coeff_scaled]
  simp only [mul_zero,AperyConstants.sinc,coeff_mk]
  rcases Nat.even_or_odd' d with ⟨a,rfl|rfl⟩
  · simp [pow_succ,mul_div_assoc]
    field_simp
  · rw [show 2*a+1+1=2*(a+1) by omega]
    simp

theorem jet_sliceModes (r n : ℕ) :
    jet (sliceModes r n) = 2 * ∑ h : Fin (r/2), C (FourierSlices.oddSlice r h.val n : ℂ) *
      scaled ((2*h.val+1)*Real.pi) AperyConstants.cosine := by
  unfold sliceModes
  rw [jet_const_mul,jet_sum]
  · simp only [jet_const_mul,jet_cos, map_ofNat]
  · intro h _
    apply contDiffAt_const.mul
    have hh : ContDiffAt ℝ ⊤ (fun t : ℝ => Real.cos ((2*h.val+1)*Real.pi*t)) 0 := by fun_prop
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hh

end
end BinomialPowerSums.FourierJets
