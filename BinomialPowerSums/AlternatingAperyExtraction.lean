import BinomialPowerSums.TrigonometricJets

/-! # Extraction of the alternating Apéry constants from the odd slices -/

namespace BinomialPowerSums.FourierJets

open Finset Filter PowerSeries Companions AperyConstants FourierTaylor FourierSlices
open scoped Topology

noncomputable section

/-- The rational factors for the odd Fourier modes. The first mode gives β. -/
def modeWeight (r j h : ℕ) : ℚ :=
  coeff (2*j) ((rescale ((2*h+1:ℕ):ℚ)) cosine * sinc⁻¹ ^r)

@[simp] theorem modeWeight_first (r j : ℕ) : modeWeight r j 0 = beta r j := by simp [modeWeight,beta]

@[simp] theorem modeWeight_zero (r h : ℕ) : modeWeight r 0 h = 1 := by
  simp only [modeWeight,Nat.mul_zero,coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,
    constantCoeff_inv,constantCoeff_sinc,inv_one,one_pow,mul_one]
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,
    constantCoeff_cosine]

private theorem scaled_rescale (c : ℝ) (q : ℚ) (f : PowerSeries ℚ) :
    scaled c (rescale q f) = scaled ((q:ℝ)*c) f := by
  ext d
  simp [coeff_scaled,coeff_rescale,mul_pow]
  ring

private theorem inverse_sinc (r : ℕ) :
    scaled Real.pi (sinc⁻¹^r) * (scaled Real.pi sinc)^r = 1 := by
  have hh : sinc⁻¹*sinc=1 := PowerSeries.inv_mul_cancel _ (by simp)
  rw [← map_pow,←map_mul,←mul_pow,hh,one_pow,map_one]

private theorem coeff_mul_congr {F G : PowerSeries ℂ} (H : PowerSeries ℂ) {d : ℕ}
    (h : ∀ i ≤ d, coeff i F = coeff i G) : coeff d (H*F) = coeff d (H*G) := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro a ha
  rw [h _ (by have hsum := Finset.mem_antidiagonal.mp ha; omega)]

/-- A match of the Taylor expansions through degree 2j makes each companion
an explicit positive-slice-weighted sum of rational trigonometric coefficients. -/
theorem companion_eq_weighted_slices (r j n : ℕ)
    (H : ∀ d ≤ 2*j, coeff d (jet (finiteKernelRow r n)) = coeff d (jet (sliceModes r n))) :
    (alternatingCompanion r j n:ℝ) =
      2 * ∑ h : Fin (r/2), ((modeWeight r j h.val:ℝ)*Real.pi^(2*j))*oddSlice r h.val n := by
  let D := scaled Real.pi (sinc⁻¹^r)
  have he := coeff_mul_congr D H
  rw [jet_finiteKernelRow,jet_sinc_pi,←mul_assoc,inverse_sinc,one_mul,coeff_map,jet_sliceModes] at he
  have hW (h : Fin (r/2)) : D * scaled ((2*h.val+1)*Real.pi) cosine =
      scaled Real.pi (rescale ((2*h.val+1:ℕ):ℚ) cosine * sinc⁻¹^r) := by
    simp only [map_mul,scaled_rescale, D]
    push_cast
    ring
  have hPS : D * (2 * ∑ h : Fin (r/2), C (oddSlice r h.val n:ℂ) *
      scaled ((2*h.val+1)*Real.pi) cosine) =
      C (2:ℂ) * ∑ h : Fin (r/2), C (oddSlice r h.val n:ℂ) *
        scaled Real.pi (rescale ((2*h.val+1:ℕ):ℚ) cosine * sinc⁻¹^r) := by
    rw [mul_left_comm,Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro h _
    rw [mul_left_comm,hW]
  rw [hPS,coeff_C_mul,map_sum] at he
  simp only [coeff_C_mul,coeff_scaled,←Complex.ofReal_pow] at he
  have hπ (d : ℕ) : ((Real.pi:ℂ)^d).re = Real.pi^d := by rw [←Complex.ofReal_pow,Complex.ofReal_re]
  have hh := congrArg Complex.re he
  simpa [alternatingCompanion,modeWeight,Complex.mul_re,hπ,mul_comm,mul_left_comm,mul_assoc] using hh

/-- Once the kernel and the paired modes agree to the required finite order,
the dominant first slice gives the alternating ratio limit. -/
theorem alternating_apery_limit_of_modes {r : ℕ} (hr : 2 ≤ r) (j : ℕ)
    (H : ∀ᶠ n in atTop, ∀ d ≤ 2*j, coeff d (jet (finiteKernelRow r n)) = coeff d (jet (sliceModes r n))) :
    Tendsto (fun n : ℕ => (alternatingCompanion r j n:ℝ)/(alternating r n:ℝ)) atTop
      (𝓝 ((beta r j:ℝ)*Real.pi^(2*j))) := by
  let w (h : Fin (r/2)) := (modeWeight r j h.val:ℝ)*Real.pi^(2*j)
  have hlim := weighted_oddSlice_limit hr w
  have hv : w ⟨0,by omega⟩ = (beta r j:ℝ)*Real.pi^(2*j) := by simp [w]
  rw [←hv]
  apply hlim.congr'
  filter_upwards [H] with n hn
  have ha := companion_eq_weighted_slices r j n hn
  have hb := companion_eq_weighted_slices r 0 n (fun i hi => hn i (by omega))
  simp only [alternatingCompanion_zero,Rat.cast_intCast,modeWeight_zero,Rat.cast_one,
      Nat.mul_zero,pow_zero,mul_one,one_mul] at hb
  rw [ha,hb]
  dsimp [w]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end
end BinomialPowerSums.FourierJets
