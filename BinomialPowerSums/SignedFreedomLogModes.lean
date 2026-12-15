import BinomialPowerSums.SignedFreedomLogTransform

/-!
# Finite Fourier expansion of the logarithmic slice

A single insertion of a logarithm leaves at least one unmarked
binomial coefficient when the exponent is at least two. This forces
the Fourier transform to vanish at every index outside the finite row.
-/

namespace BinomialPowerSums.SignedFreedom.LogKernel

open FourierSlices FourierBeta FourierSliceTransform Real Complex Finset Set MeasureTheory
open scoped FourierTransform
noncomputable section

private theorem log_integral (n k : ℕ) (hn : 0 < n) :
    (∫ x, logWave n (0-((k:ℤ)-n:ℤ)) x) / (2*π:ℂ) = marked (2*n) k := by
  let w : ℝ := 0-((k:ℤ)-n:ℤ)
  have hc : 0 < 2*π := by positivity
  have hw := intervalIntegral.integral_comp_mul_left (a := (-(1/2):ℝ)) (b := 1/2)
    (logWave n w) hc.ne'
  have hw' : (∫ x in (-(1/2):ℝ)..(1/2), logWave n w (2*π*x)) =
      marked (2*n) k := by
    unfold marked
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-(1/2):ℝ)≤1/2)] at hx
    have hx' : 2*π*x ∈ Icc (-π) π := by
      constructor <;> nlinarith [hx.1,hx.2, mul_le_mul_of_nonneg_left hx.1 hc.le,
        mul_le_mul_of_nonneg_left hx.2 hc.le]
    simp only [logWave, angularWave, cosineWindow_on hx', show 2*π*x/2 = π*x by ring,
      show 2*π*x/(2*π) = x by field_simp,A,B,phase_cos,Complex.ofReal_mul,Complex.ofReal_ofNat]
    by_cases hz : Real.cos (π*x) = 0
    · simp [hz,hn.ne']
    rw [Real.log_mul two_ne_zero hz,L,mul_pow _ (Complex.exp _),mul_assoc _ ((Complex.exp _ )^_) (phase _ _),
      ← Complex.exp_nat_mul]
    congr 2
    unfold phase w
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  rw [hw'] at hw
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-π) π) (log_off n w),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos])]
  rw [hw, show 2*π*(-(1/2):ℝ) = -π by ring, show 2*π*(1/2:ℝ) = π by ring]
  simp [Complex.real_smul,div_eq_mul_inv,mul_comm,w]

private theorem off (r n : ℕ) (hr : 2 ≤ r) (hn : 0 < n)
    (m : ℤ) (hm : m ∉ (range (2*n+1)).image (fun k : ℕ ↦ (k:ℤ)-n)) :
    𝓕 (density (r-1) n) (m:ℝ) = 0 := by
  have hk : kernel (2*n) ((n:ℤ)+m) 0 = 0 := by
    rw [binomial]
    split
    · rw [Nat.choose_eq_zero_of_lt, Nat.cast_zero]
      by_contra! h
      exact hm (mem_image.mpr ⟨((n:ℤ)+m).toNat,mem_range_succ_iff.mpr h,by omega⟩)
    · rfl
  rw [transform _ n hn, hk,zero_pow (by omega : r-1 ≠ 0),mul_zero]

theorem mode (r n k : ℕ) (hr : 2 ≤ r) (hn : 0 < n) (hk : k ≤ 2*n) :
    𝓕 (density (r-1) n) (((k:ℤ)-n:ℤ):ℝ) =
      2 * r * ((2*n).choose k:ℂ)^r * (H (2*n) - (H k + H (2*n-k))/2) := by
  rw [transform _ n hn,log_integral n k hn,marked_eq _ k hk,binomial,
    add_sub_cancel,if_pos (Int.natCast_nonneg k), Int.toNat_natCast,
    Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,sub_add_cancel]
  rw [show ((2*n).choose k:ℂ)^r = ((2*n).choose k:ℂ)^(r-1) * (2*n).choose k from
    by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]]
  ring

theorem finite_modes (r n : ℕ) (hr : 2 ≤ r) (hn : 0 < n) :
    modes r n =
      (-1:ℂ)^n * ∑ k ∈ range (2*n+1), (-1:ℂ)^k *
        (2 * r * ((2*n).choose k:ℂ)^r * (H (2*n) - (H k + H (2*n-k))/2)) := by
  let s := (range (2*n+1)).image (fun k : ℕ ↦ (k:ℤ)-n)
  have hs : Summable (fun m : ℤ ↦ 𝓕 (density (r-1) n) m) :=
    (hasSum_sum_of_ne_finset_zero (s:=s) (off r n hr hn)).summable
  rw [← poisson r n hr hn hs,tsum_eq_sum (s:=s) (fun m hm ↦ by
    rw [off r n hr hn m hm,mul_zero])]
  rw [show s = _ from rfl, sum_image (by
    intro a _ b _
    simp only [sub_left_inj,Int.natCast_inj]
    exact id), mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mode r n k hr hn (mem_range_succ_iff.mp hk)]
  simp only [zpow_sub₀ (by norm_num : (-1:ℂ) ≠ 0), zpow_natCast, div_eq_mul_inv,
    ← inv_pow, inv_neg_one]
  ring

end
end BinomialPowerSums.SignedFreedom.LogKernel
