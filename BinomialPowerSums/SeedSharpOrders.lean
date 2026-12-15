import BinomialPowerSums.SeedSharpPropagation
import BinomialPowerSums.CompanionBlocksEuler
import BinomialPowerSums.SeedJetEquation

/-!
# Sharp scalar differential orders at all exponents

Every nontrivial rational equation yields a nonzero Euler operator whose
formal logarithmic kernel contains the corresponding restored product
space. The indicial bound and the previously proved tensor dimensions
give the matching lower bound, including after quadratic pullback.
-/

namespace BinomialPowerSums.SeedSharp

open Polynomial Companions TensorChains SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselProductContinuation SeedBesselTensorContinuation SeedBesselCompanionContinuation
  SeedOrdinaryProductRankContinuation SeedAlternatingProductRankContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation SeedIndicialBound
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open DifferentialBound DifferentialEquation
open scoped LaurentSeries RatFunc
attribute [local instance 2000] Ring.toIntAlgebra


abbrev primary (r : ℕ) := PowerSeries.mk fun n => (ordinary r n : ℚ)
abbrev signedPrimary (r : ℕ) := PowerSeries.mk fun n => (alternating r n : ℚ)

theorem ordinary_input (r : ℕ) :
    constantSeries (fun n => (ordinary r n : ℚ)) =
      restore r (primitive r (1 : ℚ) 0) := by
  funext n
  change C (ordinary r n : ℚ) = _
  simpa only [Nat.mul_zero,ordinaryCompanion_zero] using (restore_ordinary_primitive r 0 n).symm

theorem alternating_input (r : ℕ) :
    SeedEulerTransfer.evenInput (fun n => (alternating r n : ℚ)) =
      restore r (primitive r (-1 : ℚ) 0) := by
  rw [← show alternatingCompanion r 0 = (fun n => (alternating r n : ℚ)) from
    funext (alternatingCompanion_zero r)]
  exact SeedEulerTransfer.evenInput_companion r 0

variable {s m : ℕ}

theorem ordinary_transfer (hs : 0 < s)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (primary (s+1))) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i, (Q i).natDegree ≤ m) ∧
      restoredProductSpace (s+1) ≤ solutionSpace Q ∧
      ∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        constantSeries u ∈ solutionSpace Q := by
  obtain ⟨d,Q,hQ,hdeg,ht⟩ := SeedEulerTransfer.ordinary_of_ne R hne
  refine ⟨d,Q,hQ,hdeg,ordinary_inclusion hs Q ?_,ht⟩
  rw [← ordinary_input]
  exact (ht _).mp hann

theorem alternating_transfer (hs : 0 < s)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (signedPrimary (s+1))) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i, (Q i).natDegree ≤ m) ∧
      restoredAlternatingProductSpace (s+1) ≤ solutionSpace Q ∧
      ∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        SeedEulerTransfer.evenInput u ∈ solutionSpace Q := by
  obtain ⟨d,Q,hQ,hdeg,ht⟩ := SeedEulerTransfer.alternating_of_ne R hne
  refine ⟨d,Q,hQ,hdeg,alternating_inclusion hs Q ?_,ht⟩
  rw [← alternating_input]
  exact (ht _).mp hann

/-- Exact ordinary differential order over the rational function field. -/
theorem ordinary_least (r : ℕ) (hr : 2 ≤ r) :
    IsLeast {m | HasRationalOrderAtMost m (primary r)} ((r+1)^2/8) := by
  refine ⟨ordinary_order_upper r hr,?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rintro m ⟨R,hne,hann⟩
  obtain ⟨d,Q,hQ,hdeg,hsub,_⟩ := ordinary_transfer (s := s) (by omega) R hne hann
  obtain ⟨hfd,hb⟩ := dimension_bound hQ hdeg
  exact (restoredProductSpace_finrank s).symm.le.trans ((Submodule.finrank_mono hsub).trans hb)

/-- Exact normalized alternating differential order over the rational function field. -/
theorem alternating_least (r : ℕ) (hr : 2 ≤ r) :
    IsLeast {m | HasRationalOrderAtMost m (signedPrimary r)} (r^2/4) := by
  refine ⟨alternating_order_upper r hr,?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rintro m ⟨R,hne,hann⟩
  obtain ⟨d,Q,hQ,hdeg,hsub,_⟩ := alternating_transfer (s := s) (by omega) R hne hann
  obtain ⟨hfd,hb⟩ := dimension_bound hQ hdeg
  exact (restoredAlternatingProductSpace_finrank s).symm.le.trans
    ((Submodule.finrank_mono hsub).trans hb)

theorem ordinary_least_complex (r : ℕ) (hr : 2 ≤ r) :
    IsLeast {m | HasComplexOrderAtMost m (primary r)} ((r+1)^2/8) :=
  (least_complex_order_iff _ _).mpr (ordinary_least r hr)

theorem alternating_least_complex (r : ℕ) (hr : 2 ≤ r) :
    IsLeast {m | HasComplexOrderAtMost m (signedPrimary r)} (r^2/4) :=
  (least_complex_order_iff _ _).mpr (alternating_least r hr)

end
end BinomialPowerSums.SeedSharp
