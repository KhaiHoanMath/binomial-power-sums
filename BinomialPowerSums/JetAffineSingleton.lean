import BinomialPowerSums.JetAffineLabels
import BinomialPowerSums.JetAffineSingletonAssembly

/-!
# Theorem 12.1 for one label from Theorem 1.4

The full classical image of this one homogeneous system suffices.
There is no assumption on the inhomogeneous system or its Galois
group. Each prescribed relative increment is exact for any order
respecting the homogeneous indices.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ



variable (f : Label) (hg : f.classicalImage)
include hg

theorem singleton_prescribed : AlgebraicIndependent K (jetTuple {f}) :=
  singleton_assembly f hg (high_independent f hg)

theorem singleton_prescribed_basis : IsTranscendenceBasis K (jetTuple {f}) :=
  (jetTuple_basis_iff {f}).mpr (singleton_prescribed f hg)

theorem singleton_trdeg : Algebra.trdeg K (jetField {f}) = ↑f.contribution := by
  have h := (prescribed_iff_trdeg {f}).mp (singleton_prescribed f hg)
  rw [Fintype.sum_unique] at h
  exact h

theorem singleton_steps (ord : CompanionIndex {f} → ℕ)
    (ho : OrderedHomogeneous ord) (hi : Function.Injective ord) :
    Increments K derivatives ord jetLength :=
  (increments_iff_lower_bound ord ho hi).mpr
    ((prescribed_iff_trdeg {f}).mp (singleton_prescribed f hg)).ge

theorem singleton_depths (ord : CompanionIndex {f} → ℕ)
    (ho : OrderedHomogeneous ord) (hi : Function.Injective ord) :
    relativeDepth ord = jetLength :=
  relativeDepth_eq_of_lower_bound ord ho hi
    ((prescribed_iff_trdeg {f}).mp (singleton_prescribed f hg)).ge

/-- Natural companion order. -/
theorem singleton_order_depths :
    relativeDepth (singletonOrder (f := f)) = jetLength :=
  singleton_depths f hg _ (fun _ _ _ h _ => h) (singletonOrder_injective f)

end
end BinomialPowerSums.CompanionJets
