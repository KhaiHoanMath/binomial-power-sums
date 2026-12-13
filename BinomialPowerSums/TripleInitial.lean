import BinomialPowerSums.TripleBase
import BinomialPowerSums.QuarticJetLogAll

/-! # Initial coordinates for the three seed equations

The simultaneous seed theorem gives the cubic pairs and both ordinary
quartic seed jets. The weighted Franel Wronskian is transcendental even
over the field of all seed derivatives.
-/

namespace BinomialPowerSums.QuarticJet.SeedTriple

open PrimeJet CompanionJets Companions
open scoped LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option maxHeartbeats 180000

private def indices : Fin 7 → Unit ⊕ (Fin 3 ⊕ Label) :=
  ![.inr (.inr (.ordinary 0)), .inr (.inl 0),
    .inr (.inr (.alternating 0)), .inr (.inl 2),
    .inl (), .inr (.inr (.ordinary 1)), .inr (.inl 1)]

private theorem indices_injective : Function.Injective indices := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [indices]

private theorem entries (u : Unit → L) (r : Fin 3 → L) (q : Label → L) :
    (Sum.elim u (Sum.elim r q)) ∘ indices =
      ![q (.ordinary 0), r 0, q (.alternating 0), r 2, u (), q (.ordinary 1), r 1] := by
  funext i
  fin_cases i <;> rfl

private theorem slope_eq (i : Label) : LogPair.slope i = laurentD (LogPair.value i) := by
  rw [LogPair.slope,← laurentD_jet _ 0]
  rfl

theorem initial_raw :
    AlgebraicIndependent K ![F3, laurentD F3, T3, laurentD T3, W3, f, laurentD f] := by
  have hw : AlgebraicIndependent (field seeds) (fun _ : Unit ↦ W3) :=
    algebraicIndependent_unique_type_iff.mpr W_transcendental
  have hi := (LogPair.with_rows hw).comp indices indices_injective
  simp only [LogPair.selectedSeeds, entries, slope_eq] at hi
  exact hi

end
end BinomialPowerSums.QuarticJet.SeedTriple
