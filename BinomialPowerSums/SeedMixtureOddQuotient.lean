import BinomialPowerSums.SeedMixtureOddRadial

/-!
# A projective obstruction on a fixed disk

At exponent 2m+3 ≥ 5 the quotient of the m-th weighted Euler series
by the seed tends to infinity more slowly than every negative power
of the distance to its positive singularity. This excludes algebraic
relations over coefficients analytic on the separating disk.
-/

namespace BinomialPowerSums.SeedMixture.OddSeeds

open PrimeJet Filter Topology
open scoped PowerSeries LaurentSeries
noncomputable section
attribute [local instance] PrimeJet.analyticAlgebra
set_option maxHeartbeats 600000

local notation "L" => LaurentSeries ℂ

private theorem slow_ratio (m : ℕ) (hm : 0 < m) (i : ℕ) :
    Tendsto (fun t => Real.exp (-t) * (val (2*m+3) m t / val (2*m+3) 0 t)^i)
      atTop (𝓝 0) := by
  have hu : Tendsto (fun t => Real.exp (-t) * (2^(m+2) * t)^i) atTop (𝓝 0) := by
    simpa [mul_pow,mul_assoc,mul_comm,mul_left_comm] using
      (tendsto_const_nhds (x := ((2:ℝ)^(m+2))^i)).mul
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i)
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [denominator (2*m+3) (by omega),
      (numerator_limit m).eventually (eventually_ge_atTop 0)] with t hd hn
    exact mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (div_nonneg hn (zero_le_one.trans hd.2.1)) _)
  · filter_upwards [denominator (2*m+3) (by omega),numerator m,
      (numerator_limit m).eventually (eventually_ge_atTop 0)] with t hd h hn
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg hn (zero_le_one.trans hd.2.1))
      ((div_le_self hn hd.2.1).trans h.2.2) i) (Real.exp_pos _).le

private theorem reciprocal (m : ℕ) (hm : 0 < m) :
    Tendsto (fun t => val (2*m+3) 0 t / val (2*m+3) m t) atTop (𝓝 0) := by
  let B := ∑' n, mass (2*m+3) n
  have hu : Tendsto (fun t => B / val (2*m+3) m t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (numerator_limit m).inv_tendsto_atTop.const_mul B
  apply squeeze_zero' _ _ hu
  · filter_upwards [denominator (2*m+3) (by omega),
      (numerator_limit m).eventually (eventually_ge_atTop 0)] with t hd hn
    exact div_nonneg (zero_le_one.trans hd.2.1) hn
  · filter_upwards [denominator (2*m+3) (by omega),
      (numerator_limit m).eventually (eventually_ge_atTop 0)] with t hd hn
    exact div_le_div_of_nonneg_right hd.2.2 hn

theorem quotient (m : ℕ) (hm : 0 < m) :
    Transcendental analyticRing
      (emb (PowerSeries.rescale (scale (2*m+3)) (euler (2*m+3) m)) /
        emb (PowerSeries.rescale (scale (2*m+3)) (euler (2*m+3) 0))) := by
  have hn : emb (PowerSeries.rescale (scale (2*m+3)) (euler (2*m+3) 0)) ≠ 0 := by
    apply (map_ne_zero_iff _ emb_injective).mpr
    intro h
    have hc := congrArg (PowerSeries.coeff 0) h
    simp [PowerSeries.coeff_rescale,euler] at hc
  apply analytic_quotient _ _ path (fun t => (val (2*m+3) m t:ℂ))
    (fun t => (val (2*m+3) 0 t:ℂ)) (1/28)
    (by norm_num [Metric.mem_ball,norm_div,diskRadius]) hn
  · exact (numerator m).mono fun _ ht => ht.1
  · exact (denominator (2*m+3) (by omega)).mono fun _ ht => ht.1
  · unfold path
    simpa using radius_limit.ofReal.div_const 28
  · filter_upwards [denominator (2*m+3) (by omega),
      (numerator_limit m).eventually (eventually_gt_atTop 0)] with t hd hp
    have hne : (radius t : ℂ) ≠ 1 := by
      exact_mod_cast (show radius t ≠ 1 by unfold radius; linarith [Real.exp_pos (-t)])
    exact ⟨fun h => hne ((div_left_inj' (by norm_num : (28:ℂ) ≠ 0)).mp h),
      Complex.ofReal_ne_zero.mpr hp.ne',
      Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hd.2.1).ne'⟩
  · simpa using (reciprocal m hm).ofReal
  · intro i
    have h := (slow_ratio m hm i).ofReal.mul_const (-(1:ℂ)/28)
    rw [Complex.ofReal_zero,zero_mul] at h
    apply h.congr
    intro t
    unfold path radius
    push_cast
    ring

end
end BinomialPowerSums.SeedMixture.OddSeeds
