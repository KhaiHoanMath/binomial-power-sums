import BinomialPowerSums.CoincidentHarmonicAsymptotics

/-! # Growth after the affine cancellation of the first harmonic coefficient -/
namespace BinomialPowerSums.Coincident.HarmonicRank
open Finset Filter PowerSeries HarmonicDigits
open scoped Topology PowerSeries
noncomputable section

/-- Cancel the constant and linear dependence on the exponent, using the
ordinary cubic and quartic corrections as reference points. -/
def affine (r : ℕ) : ℚ⟦X⟧ :=
  normalized r - C ((r:ℚ)-3)*normalized 4 + C ((r:ℚ)-4)*normalized 3

private theorem affine_ratio_limit (c a b : ℝ) (hb : 1 < b) :
    Tendsto (fun r : ℕ ↦ ((r:ℝ)-c)*a/((r:ℝ)*b^r)) atTop (𝓝 0) := by
  have hr : Tendsto (fun r : ℕ ↦ ((r:ℝ)-c)/(r:ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat c)
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
    have hne : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    simp [sub_div,hne]
  have hp : Tendsto (fun r : ℕ ↦ a/b^r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb)
  simpa only [one_mul] using (hr.mul hp).congr (fun r ↦ by ring)

theorem affine_limit {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun r : ℕ ↦ ((coeff n (affine r) : ℚ) : ℝ) /
      ((r:ℝ)*(peak n : ℝ)^r)) atTop (𝓝 (leading n)) := by
  have hnrm : Tendsto (fun r : ℕ ↦ ((coeff n (normalized r) : ℚ) : ℝ) /
      ((r:ℝ)*(peak n : ℝ)^r)) atTop (𝓝 (leading n)) := by
    apply (quotient_limit n).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
    have hne : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [normalized_eq,coeff_C_mul,Rat.cast_mul,Rat.cast_natCast]
    field_simp
  have hb : (1:ℝ) < peak n := by exact_mod_cast one_lt_peak hn
  have h := (hnrm.sub (affine_ratio_limit 3
      ((coeff n (normalized 4) : ℚ) : ℝ) (peak n) hb)).add
    (affine_ratio_limit 4 ((coeff n (normalized 3) : ℚ) : ℝ) (peak n) hb)
  simp only [sub_zero,add_zero] at h
  convert h using 1
  ext r
  simp only [affine,LinearMap.map_add,LinearMap.map_sub,coeff_C_mul,Rat.cast_add,Rat.cast_sub,
    Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,add_div,sub_div]

/-- The affine corrections still have a nonzero dominant term in every
coefficient of degree at least two. -/
theorem shifted_affine_limit (n : ℕ) :
    Tendsto (fun r : ℕ ↦
      (((coeff (n+2) (affine (r+5)) : ℚ) : ℝ)/(r+5:ℝ)) /
        (peak (n+2) : ℝ)^r) atTop
      (𝓝 (leading (n+2)*(peak (n+2):ℝ)^5)) := by
  have h := (affine_limit (n := n+2) (by omega)).comp
    (tendsto_add_atTop_nat 5)
  have hp : (peak (n+2) : ℝ) ≠ 0 := by exact_mod_cast (peak_pos (n+2)).ne'
  convert h.mul_const ((peak (n+2):ℝ)^5) using 1
  ext r
  dsimp only [Function.comp_apply]
  simp only [Nat.cast_add,Nat.cast_ofNat,pow_add]
  field_simp

theorem shifted_leading_pos (n : ℕ) :
    0 < leading (n+2)*(peak (n+2):ℝ)^5 :=
  mul_pos (leading_pos (by omega)) (pow_pos (by exact_mod_cast peak_pos (n+2)) _)

end
end BinomialPowerSums.Coincident.HarmonicRank
