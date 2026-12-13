import BinomialPowerSums.PrimeJetFranelJets
import BinomialPowerSums.PrimeJetInterior
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order

/-! # A coefficient ring analytic beyond the inner cubic singularity

The disk of radius 1/24 separates the singularities 1/27 and 1/16.
Every derivative of an ordinary seed through exponent four converges absolutely on
the closed disk. A nonzero element gives a nonzero analytic germ at
every point of the open disk, by uniqueness of power series.
-/

namespace BinomialPowerSums.PrimeJet

open Filter Topology PowerSeries FormalMultilinearSeries
open scoped PowerSeries LaurentSeries RatFunc NNReal ENNReal
noncomputable section

def diskRadius : ℝ≥0 := 1/24

def analyticRing : Subring ℂ⟦X⟧ where
  carrier := {f | Summable (fun n ↦ coeff n f * (diskRadius:ℂ)^n)}
  zero_mem' := by simp
  one_mem' := by
    simpa using (show HasSum _ _ from value_polynomial (diskRadius:ℂ) 1).summable
  mul_mem' := by
    intro a b ha hb
    have h := (show Value (diskRadius:ℂ) a _ from ha.hasSum).mul
      (show Value (diskRadius:ℂ) b _ from hb.hasSum)
    exact HasSum.summable h
  add_mem' := by
    intro a b ha hb
    simpa [add_mul] using ha.add hb
  neg_mem' := by
    intro a ha
    simpa using ha.neg

theorem polynomial_analytic (p : Polynomial ℂ) : (p : ℂ⟦X⟧) ∈ analyticRing :=
  HasSum.summable (value_polynomial (diskRadius:ℂ) p)

private def ml (f : analyticRing) :=
  ofScalars ℂ (fun n ↦ coeff n f.val)

private theorem radius_ge (f : analyticRing) : (diskRadius : ℝ≥0∞) ≤ (ml f).radius := by
  apply le_radius_of_summable
  have hs : Summable (fun n ↦ coeff n f.val * (diskRadius:ℂ)^n) := f.property
  simpa [ml, ofScalars_norm, norm_mul, norm_pow] using hs.norm

def localValue (f : analyticRing) := (ml f).sum

theorem analytic_value (f : analyticRing) {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) diskRadius) :
    Value z f.val (localValue f z) := by
  have hz' : z ∈ Metric.eball (0:ℂ) (ml f).radius :=
    Metric.eball_subset_eball (radius_ge f) (by rwa [Metric.eball_coe])
  have h := (ml f).hasSum hz'
  simpa only [Value, localValue, ml, ofScalars_apply_eq', smul_eq_mul] using h

theorem analytic_localValue (f : analyticRing) :
    AnalyticOnNhd ℂ (localValue f) (Metric.ball 0 diskRadius) := by
  intro z hz
  exact (ml f).analyticOnNhd z
    (Metric.eball_subset_eball (radius_ge f) (by rwa [Metric.eball_coe]))

theorem local_nonzero (f : analyticRing) (hf : f ≠ 0)
    {c : ℂ} (hc : c ∈ Metric.ball (0:ℂ) diskRadius) :
    ¬∀ᶠ z in 𝓝 c, localValue f z = 0 := by
  intro h
  have hd : 0 < diskRadius := by norm_num [diskRadius]
  have he := (analytic_localValue f).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0:ℂ) (diskRadius:ℝ)).isPreconnected hc h
  have h0 : localValue f =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show 0 < (diskRadius:ℝ) from hd)] with z hz
    exact he hz
  have hp := ((ml f).hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr hd).trans_le
    (radius_ge f))).hasFPowerSeriesAt.eq_zero_of_eventually h0
  apply hf
  apply Subtype.ext
  ext n
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) hp
  simp only [ml, coeff_ofScalars] at hcoeff
  rw [hcoeff]
  rfl

theorem ordinary_derivatives_analytic {r : ℕ} (hr : 0 < r) (hr' : r ≤ 4) (d : ℕ) :
    (derivative ℂ)^[d] (mk fun n ↦ (ordinary r n : ℂ)) ∈ analyticRing := by
  have h := (summable_descFactorial_mul_geometric_of_norm_lt_one d
    (by norm_num : ‖(16/24:ℝ)‖ < 1)).mul_right ((16:ℝ)^d)
  apply Summable.of_norm
  refine h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
  intro n
  have hf : (ordinary r (n+d) : ℝ) ≤ 16^(n+d) := by
    have h' : ordinary r (n+d) ≤ 16^(n+d) :=
      (Dixon.ordinary_bound hr _).trans (Nat.pow_le_pow_left (show 2^r ≤ 16 from
        Nat.pow_le_pow_right (by decide : 0 < 2) hr') _)
    exact_mod_cast h'
  simp only [coeff_iterate_derivative, coeff_mk, norm_mul, norm_pow,
    Complex.norm_natCast, Nat.add_descFactorial_eq_ascFactorial]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf
    (Nat.cast_nonneg _)) (pow_nonneg (norm_nonneg _) n))
  have hr0 : ‖(diskRadius:ℂ)‖ = (24:ℝ)⁻¹ := by norm_num [diskRadius]
  rw [hr0, pow_add, div_eq_mul_inv, mul_pow]
  exact le_of_eq (by ring)

end
end BinomialPowerSums.PrimeJet
