import BinomialPowerSums.CoincidentBoundaryHarmonic
import BinomialPowerSums.WeightedHarmonicGap
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # The harmonic coefficient ratio, uniformly in the positive exponent

The symmetric harmonic weight is smallest at the centre of a Pascal row.
Together with the binomial comparison this squeezes the actual normalized
harmonic numerator to `log 2`, even when the positive exponent varies with
the row. No concentration or fixed-exponent asymptotic estimate is needed.
-/

namespace BinomialPowerSums.Coincident.HarmonicRank
open Finset Filter Topology
noncomputable section

theorem symmetricWeight_center_le {n k : ℕ} (hk : k ≤ n) :
    symmetricWeight n (n/2) ≤ symmetricWeight n k := by
  by_cases h : k ≤ n/2
  · exact symmetricWeight_antitone h (le_refl _)
  · have h' : n-k ≤ n/2 := by omega
    simpa only [symmetricWeight_symm hk] using
      symmetricWeight_antitone h' (le_refl (n/2))

theorem raw_mean_center_lower (r n : ℕ) :
    (symmetricWeight n (n/2):ℝ) ≤ (raw r n:ℝ)/(ordinary r n:ℝ) := by
  have hp : (0:ℝ) < ordinary r n := by exact_mod_cast ordinary_pos r n
  apply (le_div_iff₀ hp).mpr
  have h : symmetricWeight n (n/2)*(ordinary r n:ℚ) ≤ raw r n := by
    rw [raw_symmetric]
    simp only [ordinary,Nat.cast_sum,Nat.cast_pow,mul_sum]
    apply sum_le_sum
    intro k hk
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left
      (symmetricWeight_center_le (mem_range_succ_iff.mp hk))
      (pow_nonneg (Nat.cast_nonneg (α := ℚ) _) _)
  exact_mod_cast h

theorem raw_mean_harmonic_lower (r n : ℕ) :
    (_root_.harmonic n:ℝ)-_root_.harmonic (n/2+1) ≤
      (raw r n:ℝ)/(ordinary r n:ℝ) := by
  apply le_trans _ (raw_mean_center_lower r n)
  have h₁ : _root_.harmonic (n/2) ≤ _root_.harmonic (n/2+1) :=
    Companions.harmonic_mono (by omega)
  have h₂ : _root_.harmonic (n-n/2) ≤ _root_.harmonic (n/2+1) :=
    Companions.harmonic_mono (by omega)
  unfold symmetricWeight
  exact_mod_cast (show _root_.harmonic n-_root_.harmonic (n/2+1) ≤
    _root_.harmonic n-(_root_.harmonic (n/2)+_root_.harmonic (n-n/2))/2 by linarith)

private theorem half_ratio_limit :
    Tendsto (fun n : ℕ ↦ (n:ℝ)/((n/2+1:ℕ):ℝ)) atTop (𝓝 2) := by
  have hlim : Tendsto (fun n : ℕ ↦ 2*((n:ℝ)/(n+2))) atTop (𝓝 2) := by
    simpa only [mul_one] using (tendsto_natCast_div_add_atTop (2:ℝ)).const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
  · intro n
    dsimp only
    have hfloor : (2:ℝ)*(n/2:ℕ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    have hp : (0:ℝ) < ((n/2+1:ℕ):ℝ) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · intro n
    dsimp only
    apply (div_le_iff₀ (by positivity : (0:ℝ) < ((n/2+1:ℕ):ℝ))).mpr
    exact_mod_cast (show n ≤ 2*(n/2+1) by omega)

theorem harmonic_half_gap_limit :
    Tendsto (fun n : ℕ ↦ (_root_.harmonic n:ℝ)-_root_.harmonic (n/2+1))
      atTop (𝓝 (Real.log 2)) := by
  have hhalf : Tendsto (fun n : ℕ ↦ n/2+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))
  have hlog := (Real.continuousAt_log (by norm_num : (2:ℝ) ≠ 0)).tendsto.comp
    half_ratio_limit
  have h := (Real.tendsto_harmonic_sub_log.sub
    (Real.tendsto_harmonic_sub_log.comp hhalf)).add hlog
  simp only [sub_self,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  dsimp only [Function.comp_def]
  rw [Real.log_div (by positivity : (n:ℝ) ≠ 0) (by positivity)]
  ring

/-- The coefficient ratio tends to `log 2` for any sequence of positive
integer exponents. In particular the limit is uniform in the exponent. -/
theorem raw_mean_limit_varying (r : ℕ → ℕ) (hr : ∀ n, 1 ≤ r n) :
    Tendsto (fun n : ℕ ↦ (raw (r n) n:ℝ)/(ordinary (r n) n:ℝ))
      atTop (𝓝 (Real.log 2)) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le harmonic_half_gap_limit
    tendsto_const_nhds (fun n ↦ raw_mean_harmonic_lower (r n) n)
      (fun n ↦ (raw_mean_lt_log_two (r n) n (hr n)).le)

theorem raw_mean_limit (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ (raw r n:ℝ)/(ordinary r n:ℝ))
      atTop (𝓝 (Real.log 2)) :=
  raw_mean_limit_varying (fun _ ↦ r) (fun _ ↦ hr)

end
end BinomialPowerSums.Coincident.HarmonicRank
