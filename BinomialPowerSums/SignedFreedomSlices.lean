import BinomialPowerSums.AlternatingApery
import BinomialPowerSums.CoincidentSignedHalfNormalized
import BinomialPowerSums.SignedFreedomMoment
import BinomialPowerSums.SignedFreedomOdd
import BinomialPowerSums.SignedFreedomOddInterior
import BinomialPowerSums.CompanionJetsGroup

/-!
# Upper endpoints of the signed harmonic rows

The even seed and odd deformation are finite sums of moments of the
same kernels. Their weights on the first slice are a positive constant
and a nonzero constant times the square root of the kernel, respectively.
All other slices have strictly smaller exponential growth.
-/

namespace BinomialPowerSums.SignedFreedom

open Finset PowerSeries MeasureTheory Companions FourierSlices FourierJets
  FourierTaylor Spectra Real
open scoped PowerSeries
noncomputable section

def evenSeries (s : ℕ) := PowerSeries.map (Rat.castHom ℝ) (HalfBlocks.F s)
def oddSeries (s : ℕ) := PowerSeries.map (Rat.castHom ℝ) (HalfBlocks.H s)

def kernelAt (s h : ℕ) := sliceKernel s ((2*(h : ℝ)+1)*π)
def modeScale (s : ℕ) := 2 * ((2*π)^s)⁻¹
def oddScale (s h : ℕ) :=
  modeScale s * ((-1:ℝ)^(h+1)*((2*h+1:ℕ):ℝ)*π)

def evenMode (s h : ℕ) :=
  C (modeScale s) * moment (angleBox s) (kernelAt s h) (fun _ => 1)
def oddMode (s h : ℕ) :=
  C (oddScale s h) * moment (angleBox s) (kernelAt s h) Real.sqrt

theorem compact_angles (s : ℕ) : IsCompact (angleBox s) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem kernel_peak (s h : ℕ) :
    slicePeak s ((2*(h:ℝ)+1)*π) = alternatingValue (s+1) h := by
  rw [alternatingValue_eq,slicePeak,Nat.cast_succ]

theorem kernel_nonneg (s h : ℕ) (x : Fin s → ℝ) : 0 ≤ kernelAt s h x := sq_nonneg _

theorem kernel_le (s h : ℕ) (x : Fin s → ℝ) : kernelAt s h x ≤ alternatingValue (s+1) h :=
  (sliceKernel_le s _ x).trans_eq (kernel_peak s h)

@[simp] theorem evenSeries_zero (s : ℕ) : constantCoeff (evenSeries s) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,evenSeries,coeff_map,HalfBlocks.F,coeff_mk]
  simp

theorem even_moments (s n : ℕ) (hs : 1 ≤ s) (hn : 0 < n) :
    coeff n (evenSeries s) =
      coeff n (∑ h : Fin ((s+1)/2), evenMode s h.val) := by
  have he := companion_eq_weighted_slices (s+1) 0 n (fun d hd =>
    fourier_coeff_eq_of_isBigO (analytic_finiteKernelRow (s+1) n)
      (analytic_sliceModes (s+1) n)
      (FourierPeriodization.finiteKernelRow_sub_sliceModes (s+1) n (by omega) hn)
      (by omega : d < s+1))
  simp only [alternatingCompanion_zero,Rat.cast_intCast,modeWeight_zero,Rat.cast_one,
    Nat.mul_zero,pow_zero,mul_one,one_mul] at he
  simp only [evenSeries,coeff_map,HalfBlocks.F,coeff_mk,Rat.coe_castHom,Rat.cast_intCast,
    he,map_sum,evenMode,coeff_C_mul,moment,one_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [modeScale,oddSlice,sliceIntegral,Nat.add_sub_cancel,kernelAt]
  ring_nf
  rfl

theorem odd_moments (s : ℕ) (hs : 1 ≤ s) :
    oddSeries s = ∑ h : Fin ((s+1)/2), oddMode s h.val := by
  ext n
  simp only [oddSeries,coeff_map,HalfBlocks.H,coeff_mk,Rat.coe_castHom,
    odd_moment_all (s+1) n (by omega),map_sum,oddMode,coeff_C_mul,moment]
  apply sum_congr rfl
  intro i _
  simp only [oddScale,modeScale,Nat.add_sub_cancel,kernelAt]
  ring_nf
  rfl

variable {s : ℕ} {R : ℝ}

theorem modes_converge (h : Fin ((s+1)/2)) (hR : alternatingValue (s+1) h.val < R) :
    Converges R (evenMode s h.val) ∧ Converges R (oddMode s h.val) := by
  have hp := alternatingValue_pos (s+1) h
  have hR0 := hp.trans hR
  constructor
  · apply (Converges.const _ _).mul _ hR0
    exact moment_converges (compact_angles _) (L := 1) (fun _ => le_of_eq abs_one)
      (kernel_nonneg _ _) (kernel_le _ _) hp.le hR
  · apply (Converges.const _ _).mul _ hR0
    apply moment_converges (compact_angles _) (L := Real.sqrt (alternatingValue (s+1) h.val)) _
      (kernel_nonneg _ _) (kernel_le _ _) hp.le hR
    intro x
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (kernel_le _ _ _)


theorem pair_converges (hs : 1 ≤ s) (hR : alternatingValue (s+1) 0 < R) :
    Converges R (evenSeries s) ∧ Converges R (oddSeries s) := by
  let z : Fin ((s+1)/2) := ⟨0,by omega⟩
  have hp := (alternatingValue_pos (s+1) z).trans hR
  have hh (h : Fin ((s+1)/2)) :
      Converges R (evenMode s h.val) ∧ Converges R (oddMode s h.val) :=
    modes_converge h (((alternating_strictAnti _).antitone
      (show z ≤ h from Nat.zero_le _)).trans_lt hR)
  constructor
  · exact (Converges.sum hp univ _ (fun h _ => (hh h).1)).congr_pos
      (fun n hn => (even_moments s n hs hn).symm)
  · rw [odd_moments _ hs]
    exact Converges.sum hp univ _ (fun h _ => (hh h).2)

theorem remainder_converges (hs : 3 ≤ s) (hR : alternatingValue (s+1) 1 < R) :
    Converges R (evenSeries s - evenMode s 0) ∧ Converges R (oddSeries s - oddMode s 0) := by
  let z : Fin ((s+1)/2) := ⟨0,by omega⟩
  let i : Fin ((s+1)/2) := ⟨1,by omega⟩
  have hp := (alternatingValue_pos (s+1) i).trans hR
  have hh (h : Fin ((s+1)/2)) (hm : h ∈ univ.erase z) :
      Converges R (evenMode s h.val) ∧ Converges R (oddMode s h.val) := by
    have hne := (mem_erase.mp hm).1
    have hi : i ≤ h := Nat.one_le_iff_ne_zero.mpr (fun he => hne (Fin.ext he))
    exact modes_converge h (((alternating_strictAnti _).antitone hi).trans_lt hR)
  constructor
  · apply (Converges.sum hp (univ.erase z) _ (fun h hm => (hh h hm).1)).congr_pos
    intro n hn
    rw [map_sub,even_moments s n (by omega) hn,
      ← sum_erase_add _ _ (mem_univ z),map_add,add_sub_cancel_right]
  · rw [odd_moments s (by omega), ← sum_erase_add _ _ (mem_univ z),add_sub_cancel_right]
    exact Converges.sum hp _ _ (fun h hm => (hh h hm).2)


/-- The ratio of the two signed rows cannot be the ratio of two series
converging past the first endpoint when the denominator is a unit. -/
theorem ratio_obstruction (hs : 3 ≤ s) (h₁ : alternatingValue (s+1) 1 < R)
    (h₀ : R < alternatingValue (s+1) 0)
    {A B : ℝ⟦X⟧} (ha : Converges R A) (hb : Converges R B) (ha0 : constantCoeff A ≠ 0) :
    A * oddSeries s + B * evenSeries s ≠ 0 := by
  intro he
  have hp := (alternatingValue_pos (s+1) ⟨1,by omega⟩).trans h₁
  obtain ⟨hF,hH⟩ := remainder_converges hs h₁
  have hv : Converges R (A * oddMode s 0 + B * evenMode s 0) := by
    have h := ((Converges.zero R).sub ((ha.mul hH hp).add (hb.mul hF hp) hp) hp)
    rwa [show (0:ℝ⟦X⟧) - (A * (oddSeries s - oddMode s 0) + B * (evenSeries s - evenMode s 0)) =
      A * oddMode s 0 + B * evenMode s 0 by rw [← he]; ring] at h
  have hpt (t : ℝ) (ht : 0 < t) (hlt : t < alternatingValue (s+1) 0) :
      ∃ x ∈ interior (angleBox s), kernelAt s 0 x = t := by
    have heq := kernel_peak s 0
    simp only [Nat.cast_zero,mul_zero,zero_add,one_mul] at heq
    simpa only [kernelAt,Nat.cast_zero,mul_zero,zero_add,one_mul] using
      slice_interior (by omega : 0 < s) t ht (hlt.trans_eq heq.symm)
  have hA := ha.mul (Converges.const R (oddScale s 0)) hp
  have hB := hb.mul (Converges.const R (modeScale s)) hp
  have hne : coeff 0 (A * C (oddScale s 0)) ≠ 0 := by
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_C]
    apply mul_ne_zero ha0
    simp only [oddScale,modeScale,Nat.zero_add,pow_one,Nat.mul_zero,Nat.cast_one]
    have := Real.pi_pos
    exact mul_ne_zero (by positivity) (by simp)
  apply moment_obstruction (compact_angles _) (continuous_sliceKernel _ _) (kernel_nonneg s 0)
    (kernel_le s 0) hpt hp h₀ hA hB hne
  rwa [mul_assoc,mul_assoc B]

end
end BinomialPowerSums.SignedFreedom
