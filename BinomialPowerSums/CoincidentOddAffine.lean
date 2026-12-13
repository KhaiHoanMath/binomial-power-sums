import BinomialPowerSums.CoincidentOddAsymptotics

/-! # Growth after subtracting the reference odd harmonic quotient -/
namespace BinomialPowerSums.Coincident.OddHarmonicRank
open Finset Filter PowerSeries HarmonicRank SignedHarmonicDigits
open scoped Topology PowerSeries
noncomputable section

theorem affine_limit {n : ℕ} (hn : 0 < n) :
    Tendsto (fun s : ℕ => ((coeff n (halfAffine s):ℚ):ℝ)/(peak (2*n+1):ℝ)^(s+1))
      atTop (𝓝 (leading n)) := by
  have hb : (1:ℝ) < peak (2*n+1) := by exact_mod_cast one_lt_peak (by omega : 2 ≤ 2*n+1)
  have hc : Tendsto (fun s : ℕ => ((coeff n (halfReduced 3):ℚ):ℝ)/(peak (2*n+1):ℝ)^(s+1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt hb).comp
      (tendsto_add_atTop_nat 1))
  have h := (quotient_limit n).sub hc
  simp only [sub_zero] at h
  convert h using 1
  ext s
  rw [halfAffine,LinearMap.map_sub,Rat.cast_sub,sub_div,halfReduced_eq]

theorem shifted_affine_limit (n : ℕ) :
    Tendsto (fun s : ℕ => ((coeff (n+1) (halfAffine (s+4)):ℚ):ℝ)/(peak (2*(n+1)+1):ℝ)^s)
      atTop (𝓝 (leading (n+1)*(peak (2*(n+1)+1):ℝ)^5)) := by
  have h := (affine_limit (n := n+1) (by omega)).comp (tendsto_add_atTop_nat 4)
  have hp : (peak (2*(n+1)+1):ℝ)≠0 := by exact_mod_cast (peak_pos (2*(n+1)+1)).ne'
  convert h.mul_const ((peak (2*(n+1)+1):ℝ)^5) using 1
  ext s
  dsimp only [Function.comp_apply]
  rw [show s+4+1=s+5 by omega,pow_add]
  field_simp

theorem shifted_leading_ne_zero (n : ℕ) :
    leading (n+1)*(peak (2*(n+1)+1):ℝ)^5 ≠ 0 := by
  exact mul_ne_zero (leading_neg (n+1)).ne
    (pow_ne_zero _ (by exact_mod_cast (peak_pos (2*(n+1)+1)).ne'))

end
end BinomialPowerSums.Coincident.OddHarmonicRank
