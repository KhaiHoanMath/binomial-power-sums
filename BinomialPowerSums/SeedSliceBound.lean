import BinomialPowerSums.SeedSlicePeaks
import BinomialPowerSums.AlternatingApery
import BinomialPowerSums.AlternatingDominantRoot

/-! # Growth on the positive axis for alternating seeds -/

namespace BinomialPowerSums.LucasRelations
open FourierSlices FourierTaylor FourierJets Companions Spectra TorusSymbol
open Filter Finset Topology
noncomputable section

/-- A uniform harmonic majorant at the dominant singularity. -/
theorem alternating_upper {r : ℕ} (hr : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (alternating r n : ℝ) ≤
      C * Spectra.alternatingValue r 0 ^ n / ((n:ℝ)+1) := by
  have hr' : 2 ≤ r := by omega
  have hj : 1 ≤ r/2 := by omega
  have hj' : (1:ℝ) ≤ ((r/2:ℕ):ℝ) := by exact_mod_cast hj
  refine ⟨2*((r/2:ℕ):ℝ),by linarith,?_⟩
  intro n
  by_cases hn : n = 0
  · subst n; simp only [alternating_zero,Int.cast_one,pow_zero,mul_one,Nat.cast_zero,zero_add,
      div_one]; linarith
  have hb := companion_eq_weighted_slices r 0 n (fun i hi =>
    fourier_coeff_eq_of_isBigO (analytic_finiteKernelRow r n) (analytic_sliceModes r n)
      (FourierPeriodization.finiteKernelRow_sub_sliceModes r n hr' (by omega)) (by omega))
  simp only [alternatingCompanion_zero,Rat.cast_intCast,modeWeight_zero,Rat.cast_one,
    Nat.mul_zero,pow_zero,mul_one,one_mul] at hb
  rw [hb]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
    (fun (i : Fin (r/2)) _ => oddSlice_upper hr (by omega : 0 < n) i))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Beyond the positive boundary the summands grow geometrically. -/
theorem alternating_outside {r : ℕ} (hr : 3 ≤ r) {x : ℝ} (hx : 1 < alternatingValue r 0 * x) :
    ¬ Summable (fun n : ℕ ↦ (alternating r n:ℝ) * x^n) := by
  have hv : 0 < alternatingValue r 0 := alternatingValue_pos r ⟨0, by omega⟩
  have hx' : 0 < x := pos_of_mul_pos_right (lt_trans zero_lt_one hx) hv.le
  have hp (n : ℕ) : (0:ℝ) < alternating r n := by
    exact_mod_cast alternating_pos (by omega : 2 ≤ r) n
  obtain ⟨q,hq,hqx⟩ := exists_between hx
  refine not_summable_of_ratio_norm_eventually_ge hq
    (Eventually.frequently (Eventually.of_forall (fun n => norm_ne_zero_iff.mpr
      (mul_pos (hp n) (pow_pos hx' _)).ne'))) ?_
  filter_upwards [((Moment.alternating_ratio_limit (by omega : 2 ≤ r)).mul_const x
    ).eventually_const_lt hqx] with n h
  rw [Real.norm_of_nonneg (mul_pos (hp n) (pow_pos hx' n)).le,
    Real.norm_of_nonneg (mul_pos (hp (n+1)) (pow_pos hx' _)).le,pow_succ]
  rw [div_mul_eq_mul_div] at h
  have h' := mul_le_mul_of_nonneg_right ((lt_div_iff₀ (hp n)).mp h).le (pow_pos hx' n).le
  linarith

end
end BinomialPowerSums.LucasRelations
