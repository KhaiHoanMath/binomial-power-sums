import BinomialPowerSums.AffineGeometricReduction
import BinomialPowerSums.AffineSheafConnection

/-! # Reduction of both period families to global relative forms

We use the actual sheaf of relative forms on each affine block. Its global
sections, with their parameter connection, compute the coordinate last-boundary
quotient. Transporting the period reduction through this horizontal
isomorphism retains all rational representatives, including finite corrections.
-/

namespace BinomialPowerSums.HarmonicPeriods

open Filter PeriodSubquotient SignedBlockCoordinates RelativeTopDeRham RelativePeriodAlgebra
open AffineRegular Companions FactorCriterion MinimalSolutionTransfer CompanionBasis
open scoped Topology
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "K" => RatFunc ℚ

/-- In positive torus dimension, the block frame has a last differential. -/
def positiveBlockFrame {s c : ℕ} (hs : 0 < s) : Index s c ≃ Fin ((s+c-1)+1) :=
  finSumFinEquiv.trans (finCongr (by omega))

private theorem transfer_top {U V W : Type} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (C : DifferentialProperty.{0,0} K) (hC : SerreClosed C)
    (D : Connection K U) (E : Connection K V) (F : Connection K W)
    (a : U ≃ₗ[K] V) (b : U ≃ₗ[K] W) (ha : D.Horizontal E a.toLinearMap)
    (hb : D.Horizontal F b.toLinearMap) (he : C E) : C F := by
  apply hC.equiv E F (a.symm.trans b) _ he
  intro y
  obtain ⟨x, rfl⟩ := a.surjective y
  change b (a.symm (E.deriv (a x))) = F.deriv (b (a.symm (a x)))
  have h : a (D.deriv x) = E.deriv (a x) := ha x
  rw [← h, a.symm_apply_apply, a.symm_apply_apply]
  exact hb x

/-- Membership of the global-section cohomology of a block in a class
of differential modules. -/
def SheafBlockMember (C : DifferentialProperty.{0,0} K) {s c : ℕ} (hs : 0 < s)
    (B : MvPolynomial (Index s c) K) : Prop :=
  C (chartGlobalTopConnection B (positiveBlockFrame hs))

set_option maxHeartbeats 1500000 in
theorem affine_property_of_sheaf {s c : ℕ} (hs : 0 < s)
    (B : MvPolynomial (Index s c) K) (C : DifferentialProperty.{0,0} K) (hC : SerreClosed C)
    (hb : SheafBlockMember C hs B) : C (rationalConnection B) :=
  transfer_top C hC (topCohomologyConnection B (positiveBlockFrame hs))
    (chartGlobalTopConnection B (positiveBlockFrame hs)) (openConnection B)
    (chartGlobalTopEquiv B (positiveBlockFrame hs)) (affineTopCohomologyEquiv B (positiveBlockFrame hs))
    (chartGlobalTop_horizontal B (positiveBlockFrame hs))
    (affineTopCohomologyEquiv_horizontal B (positiveBlockFrame hs)) hb

/-- A criterion using the top cohomology of the complexes of actual global
sections of the relative sheaves of a finite set of period blocks. -/
def HasSheafPeriodReduction {s q : ℕ} (hs : 0 < s) (u : ℕ → ℚ) (growth : ℝ) : Prop :=
  ∃ (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
    (B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e),
    ∀ z : ℂ, growth * ‖z‖ < 1 → ∃ E : Connection K (representativeJetMap u z).range,
      (∀ a, E.deriv ((representativeJetMap u z).rangeRestrict a) =
        (representativeJetMap u z).rangeRestrict (operatorConnection.deriv a)) ∧
      ∀ C : DifferentialProperty.{0,0} K, SerreClosed C → C TorusResidue.scalarConnection →
        (∀ j, ∀ e ∈ (P j).support, SheafBlockMember C hs (clearedPole s e (B j e))) → C E

attribute [local irreducible] SheafBlockMember

set_option maxHeartbeats 3000000 in
theorem HasAffinePeriodQuotientOn.sheaf_reduction {s q : ℕ} (hs : 0 < s) {b : Fin q → ℚ}
    {u : ℕ → ℚ} {growth : ℝ} (h : HasAffinePeriodQuotientOn s b u growth) :
    HasSheafPeriodReduction (q := q) hs u growth := by
  obtain ⟨P, A, B, p, _, H⟩ := h.serre_reduction
  refine ⟨P, B, fun z hz => ?_⟩
  obtain ⟨_, _, E, hd, hE⟩ := H z hz
  refine ⟨E, hd, ?_⟩
  intro C hC hc hb
  apply hE C hC hc
  intro j e he
  exact affine_property_of_sheaf (s := s) (c := Fintype.card (CubeIndex e)) hs
    (clearedPole s e (B j e)) C hC (hb j e he)

/-- Global-section reduction for every rational representative of an ordinary
minimal-recurrence solution with exponent r=s+1≥3. -/
theorem ordinary_minimal_sheaf_period_reduction {s d : ℕ} (hs : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasSheafPeriodReduction (q := ((s+1)+1)/2) (by omega : 0 < s) u ((2:ℝ)^(s+1)) := by
  obtain ⟨_, _, H⟩ := ordinary_minimal_affine_quotient Q hl hm hf u hu
  exact H.sheaf_reduction (by omega)

/-- The same reduction in the normalized variable of the alternating family. -/
theorem alternating_minimal_sheaf_period_reduction {s d : ℕ} (hs : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasSheafPeriodReduction (q := (s+1)/2) (by omega : 0 < s) u (((2:ℝ)^(s+1))^2) := by
  obtain ⟨_, _, H⟩ := alternating_minimal_affine_quotient (by omega) Q hl hm hf u hu
  exact H.sheaf_reduction (by omega)

end
end BinomialPowerSums.HarmonicPeriods
