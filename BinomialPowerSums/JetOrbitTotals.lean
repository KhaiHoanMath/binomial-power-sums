import BinomialPowerSums.JetOrbitColumnsDepth
import BinomialPowerSums.JetOrbitPredecessors

/-!
# The upper bound and algebraicity assertion of Theorem 12.1

For arbitrary labels, the derivatives prescribed in the theorem contain
a transcendence basis. Hence algebraic independence of this precise tuple
is the only remaining condition for it to be a basis. In a finite
selection, equality in the upper bound forces every increment to attain
its prescribed value in any order respecting the homogeneous indices.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

local notation "K" => RatFunc ℂ

local instance (priority := 2300) prescribedAlgebra (t : Set Label) : Algebra K (jetField t) :=
  (jetField t).toSubalgebra.algebra

variable {t : Set Label}

theorem relativeDepth_le_prescribed (ord : CompanionIndex t → ℕ)
    (ho : OrderedHomogeneous ord) (i : CompanionIndex t) :
    relativeDepth ord i ≤ jetLength i := by
  by_cases hj : i.2.val < i.1.val.homogeneous
  · exact (relativeDepth_le_singleton ord ho i hj).trans (homogeneous_singleton_upper i.1.val (isolate i) hj)
  rw [jetLength,Label.depth,if_neg hj]
  exact relativeDepth_le ord i

/-- The predicted total is an unconditional upper bound. -/
theorem jetField_trdeg_le_prescribed (t : Set Label) [Fintype t] :
    Algebra.trdeg K (jetField t) ≤ ↑(∑ f : t, f.val.contribution) := by
  rw [← total_prescribed,show Algebra.trdeg K (jetField t) =
    ↑(∑ i : CompanionIndex t,relativeDepth enumeration i) from
      (relativeDepth_increments enumeration).total (enumeration_injective t),Nat.cast_le]
  exact Finset.sum_le_sum fun i _ => relativeDepth_le_prescribed _ (ordered_enumeration t) i

end
end BinomialPowerSums.CompanionJets
