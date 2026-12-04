import BinomialPowerSums.FourierTaylor
import Mathlib.Analysis.Analytic.Order

/-! # Equality of the Taylor coefficients below a deformation error bound -/

namespace BinomialPowerSums.FourierTaylor

open Filter Asymptotics
open scoped Topology

/-- An analytic difference of size `O(t^r)` has identical normalized Taylor
coefficients in all degrees strictly below `r`. -/
theorem fourier_coeff_eq_of_isBigO {f g : ℝ → ℂ} {r d : ℕ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : (fun t ↦ f t - g t) =O[𝓝 0] (fun t : ℝ ↦ t^r)) (hd : d < r) :
    PowerSeries.coeff d (jet f) = PowerSeries.coeff d (jet g) := by
  let F := fun t ↦ f t - g t
  have ha : AnalyticAt ℝ F 0 := hf.fun_sub hg
  have horder : r ≤ analyticOrderAt F 0 := by
    by_contra! hh
    obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hh)
    have hkr : k < r := by exact_mod_cast (hk ▸ hh)
    obtain ⟨u,hu,hu0,he⟩ := ha.analyticOrderAt_eq_natCast.mp hk.symm
    obtain ⟨C,hb⟩ := h.bound
    have he' : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖u t‖ ≤ C*‖t‖^(r-k) := by
      filter_upwards [he.filter_mono nhdsWithin_le_nhds, hb.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t ht hb ht0
      change ‖F t‖ ≤ C * ‖t^r‖ at hb
      rw [ht, sub_zero, norm_smul, norm_pow, norm_pow] at hb
      conv at hb => rhs; rw [show r = k+(r-k) by omega, pow_add]
      have hp : 0 < ‖t‖^k := pow_pos (norm_pos_iff.mpr (show t ≠ 0 from ht0)) _
      apply le_of_mul_le_mul_left (a := ‖t‖^k) _ hp
      calc
        _ ≤ _ := hb
        _ = _ := by ring
    have hlim : Tendsto (fun t : ℝ ↦ C * ‖t‖^(r-k)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ C*‖t‖^(r-k)) := by fun_prop
      simpa [zero_pow (Nat.sub_ne_zero_of_lt hkr)] using (hc.tendsto 0).mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have hz := tendsto_nhds_unique (hu.continuousAt.norm.continuousWithinAt (s := {0}ᶜ))
      (squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg (u t)) he' hlim)
    exact hu0 (norm_eq_zero.mp hz)
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp horder d hd
  change iteratedDeriv d (fun t ↦ f t-g t) 0 = 0 at hz
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_eq_zero] at hz
  simp [hz]

end BinomialPowerSums.FourierTaylor
