import BinomialPowerSums.PrimeJetLogarithm
import BinomialPowerSums.PrimeJetFranelBoundary
import BinomialPowerSums.PrimeJetBases

/-! # The ordinary cubic case of Theorem 1.5

The logarithmic growth argument proves transcendence of the Franel
series. The prime-window criterion then treats every positive
companion index. In particular, every rational basis of the cubic
solution space gives two algebraically independent generating functions.
-/

namespace BinomialPowerSums.PrimeJet

open CompanionJets Companions Filter Topology
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- The cubic binomial sum has transcendental ordinary generating series. -/
theorem cubic_transcendental :
    Transcendental (RatFunc ℂ) (series (fun n ↦ (ordinary 3 n : ℚ))) := by
  let f : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ ((ordinary 3 n : ℚ) : ℂ)
  apply slow_growth_transcendental f (fun t ↦ (radius t : ℂ)/8) (fun t ↦ (radial t : ℂ)) (1/8)
  · filter_upwards [radial_estimate] with t ht
    simpa [f] using ht.1
  · simpa using radius_limit.ofReal.div_const 8
  · filter_upwards [radial_limit.eventually (eventually_gt_atTop 0)] with t ht
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  · simpa using radial_limit.inv_tendsto_atTop.ofReal
  · intro i
    have hh := (radial_slow i).ofReal.mul_const (-(1:ℂ)/8)
    rw [Complex.ofReal_zero, zero_mul] at hh
    apply hh.congr
    intro t
    unfold radius
    push_cast
    ring

theorem cubic_seed :
    Transcendental (RatFunc ℂ)
      (series ((Label.ordinary 0).companion (Label.ordinary 0).seedIndex)) := by
  change Transcendental (RatFunc ℂ) (series (ordinaryCompanion 3 0))
  rw [show ordinaryCompanion 3 0 = (fun n ↦ (ordinary 3 n : ℚ)) by ext n; simp]
  exact cubic_transcendental

theorem cubic_companions :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i ↦ series ((Label.ordinary 0).companion i)) :=
  of_seed _ cubic_seed

theorem cubic_bases
    (B : Module.Basis (Fin 2) ℚ (Label.ordinary 0).solutions)
    (U : Fin 2 → ℕ → ℚ)
    (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
    AlgebraicIndependent (RatFunc ℂ) (fun i ↦ series (U i)) :=
  bases_of_seed (.ordinary 0) cubic_seed B U hU

end
end BinomialPowerSums.PrimeJet
