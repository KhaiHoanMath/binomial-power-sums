import BoundaryStrata.PeriodCohomology
import BinomialPowerSums.OpenStratumHypercohomologyReduction

/-! # The period module after resolution of the open face strata

To prove a Serre property of either family, it suffices to prove it for the
scalar connection and the open-stratum cohomologies on the complements of
their resolved boundaries. The resolution, its open isomorphism and the
smoothness and properness of all its boundary intersections are constructed
before the cohomological criterion is applied.
-/
namespace BinomialPowerSums.HarmonicPeriods
open AlgebraicGeometry CategoryTheory RelativeTopDeRham PeriodSubquotient FaceStratumCech
  FaceStratumDeRham SignedBlockCoordinates BoundaryResolution RelativePeriodAlgebra
  Companions FactorCriterion MinimalSolutionTransfer CompanionBasis
open scoped Topology
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "K" => RatFunc ℚ

/-- Cohomology of the derived direct image on each resolved proper scheme,
in the degrees used by the face filtration. -/
def ResolvedStrataContain {t c : ℕ} (B : MvPolynomial (Index t c) K)
    (C : DifferentialProperty.{0,0} K) (d : ℕ) : Prop :=
  ∀ (v : Fin c → Option Bool) (hv : restrictPolynomial v B ≠ 0), ∀ q ≤ d,
    C (puncturedConnection B v hv q)

/-- The period module belongs to any Serre class containing the scalar
connection and the resolved direct images of its own finite list of strata. -/
def HasResolvedPeriodReduction (s q : ℕ) (u : ℕ → ℚ) (growth : ℝ) : Prop :=
  ∃ (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
    (B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e),
    ∀ z : ℂ, growth * ‖z‖ < 1 → ∃ E : Connection K (representativeJetMap u z).range,
      (∀ a, E.deriv ((representativeJetMap u z).rangeRestrict a) =
        (representativeJetMap u z).rangeRestrict (operatorConnection.deriv a)) ∧
      ∀ C : DifferentialProperty.{0,0} K, SerreClosed C → C ExponentOneGeometry.pointConnection →
        (∀ j, ∀ e ∈ (P j).support, ResolvedStrataContain (clearedPole s e (B j e)) C
          (s + Fintype.card (CubeIndex e))) → C E

theorem representative_from_resolved_strata {s r : ℕ} {u : ℕ → ℚ} {growth : ℝ}
    (h : HasOpenStratumHypercohomologyReduction s r u growth) :
    HasResolvedPeriodReduction s r u growth := by
  obtain ⟨P, B, H⟩ := h
  refine ⟨P, B, fun z hz ↦ ?_⟩
  obtain ⟨E, hD, hE⟩ := H z hz
  refine ⟨E, hD, fun C hC h₀ hS ↦ hE C hC h₀ ?_⟩
  intro j e he v hv q hq
  let b := clearedPole s e (B j e)
  exact (punctured_mem_iff b v hv C hC q).mp (hS j e he v hv q hq)

/-- Reduction on resolved proper compactifications for ordinary binomial powers of each exponent at least three. -/
theorem ordinary_minimal_resolved_period_reduction {s d : ℕ} (hs : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasResolvedPeriodReduction s (((s+1)+1)/2) u ((2:ℝ)^(s+1)) :=
  representative_from_resolved_strata (ordinary_minimal_open_stratum_hypercohomology_reduction hs Q hl hm hf u hu)

/-- Reduction on resolved proper compactifications for alternating binomial powers in the normalized variable. -/
theorem alternating_minimal_resolved_period_reduction {s d : ℕ} (hs : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasResolvedPeriodReduction s ((s+1)/2) u (((2:ℝ)^(s+1))^2) :=
  representative_from_resolved_strata (alternating_minimal_open_stratum_hypercohomology_reduction hs Q hl hm hf u hu)

end
end BinomialPowerSums.HarmonicPeriods
