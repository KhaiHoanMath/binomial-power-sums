import BinomialPowerSums.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Logarithmic growth from the Chebyshev asymptotic -/

namespace BinomialPowerSums

open Filter Topology Real Asymptotics Finset Companions

/-- The customary Chebyshev form of PNT follows from its classical error term. -/
theorem lcm_asymptotic_of_pnt
    (h : ∃ c > 0, (Chebyshev.psi - id) =O[atTop]
      fun x : ℝ ↦ x * Real.exp (-c * (Real.log x)^((1:ℝ)/10))) :
    Tendsto (fun n : ℕ ↦ Real.log (Nat.lcmUpto n) / n) atTop (𝓝 1) := by
  obtain ⟨c, hc, h⟩ := h
  have he : Tendsto (fun x : ℝ ↦ Real.exp (-c * (Real.log x)^((1:ℝ)/10))) atTop (𝓝 0) := by
    have h₁ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10)).comp Real.tendsto_log_atTop
    simpa [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (h₁.const_mul_atTop hc)
  have he' : (fun x : ℝ ↦ Real.exp (-c * (Real.log x)^((1:ℝ)/10))) =o[atTop] (fun _ ↦ (1:ℝ)) :=
    (isLittleO_one_iff ℝ).mpr he
  have hψ : (Chebyshev.psi - id) =o[atTop] id := by
    apply h.trans_isLittleO
    exact ((isBigO_refl (fun x : ℝ ↦ x) _).mul_isLittleO he').congr_right (by intro x; simp)
  have hraw := hψ.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hone := hraw.add (tendsto_const_nhds (x := (1:ℝ)))
  apply (show Tendsto _ atTop (𝓝 (1:ℝ)) from by simpa using hone).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change (Chebyshev.psi n - (n : ℝ)) / (n : ℝ) + 1 = _
  rw [Chebyshev.psi_eq_log_lcmUpto]
  field_simp
  ring

/-- The sharp exponential growth rate for a finite ordinary companion sum.
Its only analytic input here is the logarithmic lcm asymptotic. -/
theorem ordinary_growth_of_lcm_asymptotic
    (hP : Tendsto (fun n : ℕ ↦ Real.log (Nat.lcmUpto n) / n) atTop (𝓝 1))
    (r J N₀ : ℕ) (hr : 0 < r) (c : ℕ → ℚ) (hc : c J ≠ 0) :
    Tendsto (fun n : ℕ ↦ Real.log (commonDenominator
      (fun m ↦ ∑ j ∈ range (J+1), c j * ordinaryCompanion r j m) N₀ n) / n)
      atTop (𝓝 (2*J : ℝ)) := by
  obtain ⟨K,B,_,h⟩ := ordinary_commonDenominator_log_bounds r J N₀ hr c hc
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hB : Tendsto (fun n : ℕ ↦ Real.log B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo := (hP.const_mul (2*J : ℝ)).sub (hlog.const_mul (K : ℝ))
  have hhi := (hP.const_mul (2*J : ℝ)).add hB
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [mul_one, mul_zero, sub_zero] using hlo)
    (by simpa only [mul_one, add_zero] using hhi)
  · filter_upwards [eventually_ge_atTop (max 1 N₀)] with n hn
    simpa [Function.comp_def, id_def, sub_div, mul_div_assoc] using
      div_le_div_of_nonneg_right (h n hn).1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  · filter_upwards [eventually_ge_atTop (max 1 N₀)] with n hn
    simpa [add_div, mul_div_assoc] using
      div_le_div_of_nonneg_right (h n hn).2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)

end BinomialPowerSums
