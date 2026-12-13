import BinomialPowerSums.SeedLogQuarticBounds
import BinomialPowerSums.QuarticJetIndependence

/-! # Theorem 12.1 for the ordinary quartic label

The five independent coordinates of the symmetric-square system give
the lower bound for the entire jet field. Equality in the separate upper
bounds identifies the first two seed jets and the first three companion
jets as the predicted transcendence basis.
-/

namespace BinomialPowerSums.QuarticJet
open CompanionJets
open scoped LaurentSeries RatFunc
noncomputable section

theorem trdeg_ge : 5 ≤ Algebra.trdeg K (jetField labels) := by
  let z (i : Fin 5) : jetField labels := ⟨![f,t,j,v,h] i, coordinates_mem i⟩
  have hi : AlgebraicIndependent K z :=
    AlgebraicIndependent.of_comp (jetField labels).val five_independent
  simpa using hi.cardinalMk_le_trdeg

private theorem sum_eq :
    ∑ i : CompanionIndex labels, relativeDepth singletonOrder i = ∑ i : CompanionIndex labels, jetLength i := by
  refine le_antisymm (Finset.sum_le_sum (fun i _ ↦ depth_le i)) ?_
  rw [sum_depth]
  have hl := trdeg_ge.trans_eq ((relativeDepth_increments singletonOrder).total
    (singletonOrder_injective (Label.ordinary 1)))
  exact_mod_cast hl

/-- The two relative contributions are exactly 2 and 3. -/
theorem lengths (i : CompanionIndex labels) : relativeDepth singletonOrder i = jetLength i :=
  (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ depth_le j)).mp sum_eq i (Finset.mem_univ i)

theorem enumerated_lengths (i : CompanionIndex labels) : relativeDepth enumeration i = jetLength i :=
  (singleton_enumeration_eq i).trans (lengths i)

theorem trdeg : Algebra.trdeg K (jetField labels) = 5 := by
  have ht : Algebra.trdeg K (jetField labels) =
      ↑(∑ i : CompanionIndex labels, relativeDepth singletonOrder i) :=
    (relativeDepth_increments singletonOrder).total (singletonOrder_injective _)
  rw [ht, sum_eq, sum_depth]
  norm_num

/-- Theorem 12.1 for the ordinary quartic with the exact label indexing. -/
theorem transcendence_basis : IsTranscendenceBasis K (jetTuple labels) := by
  have h := singleton_relative_basis (Label.ordinary 1)
  rw [show relativeDepth (singletonOrder (f := Label.ordinary 1)) = jetLength from funext lengths] at h
  exact h

end
end BinomialPowerSums.QuarticJet
