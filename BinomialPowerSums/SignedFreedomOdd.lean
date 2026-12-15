import BinomialPowerSums.SignedFreedomOddApproximation
import BinomialPowerSums.FourierJetOrder
import BinomialPowerSums.TrigonometricJets
import BinomialPowerSums.SharedPrimeOdd

/-!
# Odd harmonic rows as signed moments

The derivative at zero of the shifted cosine mode of index `h` introduces
the factor `(-1)^(h+1) (2h+1) π`. The normalized sinc factor contributes
zero to the first derivative, leaving the actual odd companion.
-/

namespace BinomialPowerSums.SignedFreedom

open Finset PowerSeries Filter FourierBeta FourierTaylor FourierJets FourierSlices Companions Real
open scoped Topology
noncomputable section

namespace Odd


private theorem analytic_side (k : ℕ) : AnalyticAt ℝ (sideFactor k) 0 := by
  unfold sideFactor
  apply Finset.analyticAt_fun_prod
  intro i _
  have hx : AnalyticAt ℝ (fun t : ℝ => (t:ℂ)) 0 := Complex.ofRealCLM.analyticAt _
  exact analyticAt_const.sub (hx.div analyticAt_const (by exact_mod_cast Nat.succ_ne_zero i))

private theorem analytic_kernel (k l : ℕ) : AnalyticAt ℝ (kernel (k+l) k) 0 := by
  have h : AnalyticAt ℝ (fun t : ℝ ↦ sideFactor l (-t)) 0 :=
    (show AnalyticAt ℝ (sideFactor l) (- (0:ℝ)) by simpa using analytic_side l).comp (by fun_prop)
  have h₁ := analytic_side k
  have h₂ := h₁.mul h
  apply ((analyticAt_const (v := ((k+l).choose k:ℂ)) |>.mul analytic_sinc_pi).div h₂ (by simp)).congr
  filter_upwards [h₁.continuousAt.eventually_ne (by simp : sideFactor k 0 ≠ 0),
    h.continuousAt.eventually_ne (by simp : sideFactor l (-0) ≠ 0)] with t ht ht'
  simp only [Pi.div_apply, Pi.mul_apply, ← kernel_deformed_row]
  field_simp

private theorem analytic_row (r n : ℕ) : AnalyticAt ℝ (oddRow r n) 0 := by
  unfold oddRow
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro k hk
  apply analyticAt_const.mul
  apply AnalyticAt.pow
  have he : k+(2*n+1-k)=2*n+1 := Nat.add_sub_of_le (mem_range_succ_iff.mp hk)
  exact he ▸ analytic_kernel k (2*n+1-k)

/-- Every Taylor coefficient of the finite odd row is obtained by
multiplying the rational deformation by a power of sinc. -/
theorem jet_row (r n : ℕ) :
    jet (oddRow r n) =
      jet (fun t : ℝ => (Real.sinc (Real.pi*t):ℂ)) ^ r *
        PowerSeries.map (Rat.castHom ℂ) ((-1)^n * row (-1) r (2*n+1) reciprocalWeight) := by
  unfold oddRow
  rw [jet_const_mul,jet_sum]
  · simp only [map_mul,map_pow,map_neg,map_one,map_row]
    rw [mul_left_comm]
    congr 1
    rw [row,Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    have h : k+(2*n+1-k)=2*n+1 := Nat.add_sub_of_le (mem_range_succ_iff.mp hk)
    have hh := jet_kernel k (2*n+1-k)
    rw [h] at hh
    rw [jet_const_mul,jet_pow (h ▸ (analytic_kernel k (2*n+1-k)).contDiffAt),hh]
    simp [reciprocalWeight,mul_pow]
    ring
  · intro k hk
    have h : k+(2*n+1-k)=2*n+1 := Nat.add_sub_of_le (mem_range_succ_iff.mp hk)
    exact contDiffAt_const.mul ((h ▸ (analytic_kernel k (2*n+1-k)).contDiffAt).pow r)

private theorem row_one (r n : ℕ) :
    coeff 1 (jet (oddRow r n)) = (oddCompanion r n:ℂ) := by
  have h₀ : constantCoeff (scaled Real.pi AperyConstants.sinc) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_scaled, coeff_zero_eq_constantCoeff_apply]
    simp
  have h₁ : coeff 1 (scaled Real.pi AperyConstants.sinc) = 0 := by
    rw [coeff_scaled, AperyConstants.sinc, coeff_mk]
    norm_num
  rw [jet_row, jet_sinc_pi, coeff_one_mul, coeff_one_pow, h₁, map_pow, h₀,
    coeff_map, show (-1 : PowerSeries ℚ)^n = C ((-1:ℚ)^n) by simp, coeff_C_mul]
  simp [oddCompanion]

private theorem analytic_mode (h : ℕ) :
    AnalyticAt ℝ (fun t : ℝ ↦ (Real.cos ((2*(h:ℝ)+1)*π*(t+1/2)):ℂ)) 0 := by
  have hh : AnalyticAt ℝ (fun t : ℝ ↦ Real.cos ((2*(h:ℝ)+1)*π*(t+1/2))) 0 := by fun_prop
  exact (Complex.ofRealCLM.analyticAt _).comp hh

private theorem analytic_modes (r n : ℕ) :
    AnalyticAt ℝ (fun t : ℝ ↦ modes r n (t+1/2)) 0 := by
  unfold modes
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul (analytic_mode _)

private theorem mode_one (h : ℕ) :
    coeff 1 (jet (fun t : ℝ ↦ (Real.cos ((2*(h:ℝ)+1)*π*(t+1/2)):ℂ))) =
      (((-1:ℝ)^(h+1)*((2*h+1:ℕ):ℝ)*π:ℝ):ℂ) := by
  have hd := (((hasDerivAt_id' (0:ℝ)).add_const (1/2)).const_mul ((2*(h:ℝ)+1)*π)).cos.ofReal_comp
  rw [coeff_jet, iteratedDeriv_one, hd.deriv,
    show (2*(h:ℝ)+1)*π*(0+1/2) = π/2 + h*π by ring,
    Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
  simp [pow_succ]
  ring

end Odd

open BinomialPowerSums.SignedFreedom.Odd

/-- The exact odd harmonic moment formula, including the first row. -/
theorem odd_moment_all (r n : ℕ) (hr : 2 ≤ r) :
    (oddCompanion r n : ℝ) =
      ∑ h : Fin (r/2), 2*((-1:ℝ)^(h.val+1)*((2*h.val+1:ℕ):ℝ)*Real.pi) *
        (((2*Real.pi)^(r-1))⁻¹ * ∫ x in angleBox (r-1),
          Real.sqrt (sliceKernel (r-1) ((2*(h.val:ℝ)+1)*Real.pi) x) *
            (sliceKernel (r-1) ((2*(h.val:ℝ)+1)*Real.pi) x)^n) := by
  have h := fourier_coeff_eq_of_isBigO (analytic_row r n) (analytic_modes r n)
    (approximation r n hr) (by omega : 1 < r)
  rw [row_one, show (fun t : ℝ ↦ modes r n (t+1/2)) =
      (fun t : ℝ ↦ 2 * ∑ i : Fin (r/2), (slice r i.val n : ℂ) *
        Real.cos ((2*(i.val:ℝ)+1)*π*(t+1/2))) by rfl, jet_const_mul,
      coeff_C_mul, jet_sum] at h
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast,h,map_sum,Finset.mul_sum,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [jet_const_mul,coeff_C_mul,mode_one]
    simp only [slice,moment,weight,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  · intro i _
    exact contDiffAt_const.mul (analytic_mode _).contDiffAt

end
end BinomialPowerSums.SignedFreedom
