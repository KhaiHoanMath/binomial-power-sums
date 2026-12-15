import BinomialPowerSums.SignedFreedomLog
import BinomialPowerSums.SignedFreedomLogDigits
import BinomialPowerSums.SignedFreedomLogEndpoint
import BinomialPowerSums.SignedFreedomGap

/-!
# Even signed harmonic ratios at all exponents

The harmonic numerator vanishes in degree zero. Shifting down by
one replaces its logarithm by the continuous weight `t log t`.
The endpoint obstruction now applies to individual ratios, then the
same separation of spectral radii as for the odd ratios applies.
-/

namespace BinomialPowerSums.SignedFreedom

open Finset PowerSeries Spectra Coincident.SignedHarmonicDigits FourierSlices Real
  MeasureTheory Digits
open scoped PowerSeries
noncomputable section
set_option backward.isDefEq.respectTransparency false

def logShift (s : ℕ) : ℚ⟦X⟧ :=
  mk (fun n => (-1:ℚ)^(n+1) * evenH (s+1) (2*(n+1)))

def logRow (s : ℕ) : ℝ⟦X⟧ := PowerSeries.map (Rat.castHom ℝ) (logShift s)

def logMode (s h : ℕ) :=
  C (((2*π)^s)⁻¹) * moment (angleBox s) (kernelAt s h) (fun t => Real.log t * t)

theorem log_moments (s : ℕ) (hs : 1 ≤ s) :
    logRow s = ∑ h : Fin ((s+1)/2), logMode s h.val := by
  ext n
  simp only [logRow,coeff_map,logShift,coeff_mk,Rat.coe_castHom,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_neg,Rat.cast_one,log_moment (s+1) (n+1) (by omega) (by omega),
    map_sum,logMode,coeff_C_mul,moment,Nat.add_sub_cancel,kernelAt]
  apply sum_congr rfl
  intro i _
  simp only [pow_succ',mul_assoc]
  rfl

variable {s : ℕ} {R : ℝ}

theorem log_mode_converges (h : Fin ((s+1)/2)) (hR : alternatingValue (s+1) h.val < R) :
    Converges R (logMode s h.val) := by
  have hp := alternatingValue_pos (s+1) h
  apply (Converges.const _ _).mul _ (hp.trans hR)
  obtain ⟨L,hL⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=alternatingValue (s+1) h.val)
    ).exists_bound_of_continuousOn continuous_log_mul_self.continuousOn
  apply moment_converges (compact_angles _) (L := L) _
    (kernel_nonneg _ _) (kernel_le _ _) hp.le hR
  intro x
  rw [←Real.norm_eq_abs]
  exact hL _ ⟨kernel_nonneg _ _ _,kernel_le _ _ _⟩

theorem log_converges (hs : 1 ≤ s) (hR : alternatingValue (s+1) 0 < R) :
    Converges R (logRow s) := by
  let z : Fin ((s+1)/2) := ⟨0,by omega⟩
  have hp := (alternatingValue_pos (s+1) z).trans hR
  rw [log_moments s hs]
  exact Converges.sum hp univ _ fun h _ => log_mode_converges h
    (((alternating_strictAnti _).antitone (show z ≤ h from Nat.zero_le _)).trans_lt hR)

theorem log_ratio_obstruction (hs : 3 ≤ s) (h₁ : alternatingValue (s+1) 1 < R)
    (h₀ : R < alternatingValue (s+1) 0)
    {A B : ℝ⟦X⟧} (ha : Converges R A) (hb : Converges R B) (ha0 : constantCoeff A ≠ 0) :
    A * logRow s + B * evenSeries s ≠ 0 := by
  intro he
  let z : Fin ((s+1)/2) := ⟨0,by omega⟩
  let i : Fin ((s+1)/2) := ⟨1,by omega⟩
  have hp := (alternatingValue_pos (s+1) i).trans h₁
  have hF := (remainder_converges hs h₁).1
  have hH : Converges R (logRow s - logMode s 0) := by
    rw [log_moments s (by omega), ← sum_erase_add _ _ (mem_univ z),add_sub_cancel_right]
    apply Converges.sum hp
    intro h hm
    have hne := (mem_erase.mp hm).1
    have hi : i ≤ h := Nat.one_le_iff_ne_zero.mpr (fun he => hne (Fin.ext he))
    exact log_mode_converges h (((alternating_strictAnti _).antitone hi).trans_lt h₁)
  have hv : Converges R (A * logMode s 0 + B * evenMode s 0) := by
    have h := ((Converges.zero R).sub ((ha.mul hH hp).add (hb.mul hF hp) hp) hp)
    rwa [show (0:ℝ⟦X⟧) - (A * (logRow s - logMode s 0) + B * (evenSeries s - evenMode s 0)) =
      A * logMode s 0 + B * evenMode s 0 by rw [← he]; ring] at h
  have hpt (t : ℝ) (ht : 0 < t) (hlt : t < alternatingValue (s+1) 0) :
      ∃ x ∈ interior (angleBox s), kernelAt s 0 x = t := by
    have heq := kernel_peak s 0
    simp only [Nat.cast_zero,mul_zero,zero_add,one_mul] at heq
    simpa only [kernelAt,Nat.cast_zero,mul_zero,zero_add,one_mul] using
      slice_interior (by omega : 0 < s) t ht (hlt.trans_eq heq.symm)
  have hA := ha.mul (Converges.const R (((2*π)^s)⁻¹)) hp
  have hB := hb.mul (Converges.const R (modeScale s)) hp
  have hne : coeff 0 (A * C (((2*π)^s)⁻¹)) ≠ 0 := by
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_C]
    exact mul_ne_zero ha0 (by positivity)
  apply log_moment_obstruction (compact_angles _) (continuous_sliceKernel _ _) (kernel_nonneg s 0)
    (kernel_le s 0) hpt hp h₀ hA hB hne
  rwa [mul_assoc,mul_assoc B]

def logRatio (s : ℕ) := PowerSeries.map (Rat.castHom ℝ) (logShift s * halfInverse s)

theorem log_ratio_independent {ι : Type*} (e : ι → ℕ) (hs : ∀ i, 3 ≤ e i)
    (hinj : Function.Injective e) :
    LinearIndependent ℝ (fun i => logRatio (e i)) := by
  apply independent_of_endpoint logRatio logRow (fun _ => 1) (fun _ => one_ne_zero) _
    log_converges (fun h h₁ h₀ ha hb => log_ratio_obstruction h h₁ h₀ ha hb) e hs hinj
  intro s
  rw [map_one,one_mul,evenSeries,logRatio,←map_mul,mul_left_comm,half_seed_inverse,mul_one,logRow]

theorem log_shift_independent {ι : Type*} (e : ι → ℕ) (hs : ∀ i, 3 ≤ e i)
    (hinj : Function.Injective e) :
    LinearIndependent ℚ (fun i => logShift (e i) * halfInverse (e i)) := by
  let φ := (PowerSeries.map (Rat.castHom ℝ)).toAddMonoidHom.toRatLinearMap
  apply LinearIndependent.of_comp φ
  exact (log_ratio_independent e hs hinj).restrict_scalars' ℚ

theorem log_normalized_independent {ι : Type*} (e : ι → ℕ) (hs : ∀ i, 3 ≤ e i)
    (hinj : Function.Injective e) :
    LinearIndependent ℚ (fun i => logNormalized (e i)) := by
  have hx (s : ℕ) : logNormalized s = X * (logShift s * halfInverse s) := by
    have he : logSeries s = X * logShift s := by
      ext n
      cases n with
      | zero => simp [logSeries,evenH,Digits.harmonic]
      | succ n =>
        rw [← pow_one (X : ℚ⟦X⟧),coeff_X_pow_mul]
        simp only [logSeries,logShift,coeff_mk]
    rw [logNormalized,he,mul_assoc]
  rw [linearIndependent_iff']
  intro T a h i hi
  simp only [hx,←mul_smul_comm,←mul_sum] at h
  exact linearIndependent_iff'.mp (log_shift_independent e hs hinj) T a
    (by simpa only [mul_smul_comm] using (mul_eq_zero.mp h).resolve_left X_ne_zero) i hi

end
end BinomialPowerSums.SignedFreedom
