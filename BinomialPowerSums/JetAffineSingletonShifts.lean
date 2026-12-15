import BinomialPowerSums.JetAffineSingletonTails

/-!
# The same successive degrees after shifting every row independently

For any set of labels the actual derivative fields and increments do
not change if the rows are shifted and their representatives are
altered in finitely many places. In particular, any sharp finite
calculation gives a shifted transcendence basis with exactly the
same lengths. No regularity of the shifts is assumed.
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



attribute [local instance] tailsBase tailsModule tailsTower

variable {t : Set Label} (u : CompanionIndex t → ℕ → ℚ)
  (hu : ∀ i, (u i : SequenceGerm) = (i.1.val.companion i.2 : SequenceGerm))
  (s : CompanionIndex t → ℕ)

def shiftedRows (i : CompanionIndex t) (j : ℕ) := jet (u i) (s i + j)

theorem shiftedRows_step (i : CompanionIndex t) (j : ℕ) :
    laurentD (shiftedRows u s i j) = shiftedRows u s i (j+1) :=
  laurentD_jet (u i) (s i+j)

include hu

theorem shiftedRows_single (i : CompanionIndex t) :
    IntermediateField.adjoin K (range (shiftedRows u s i)) =
      IntermediateField.adjoin K (range (derivatives i)) :=
  (row_tail i.1.val (u i) (by rw [hu]; exact i.1.val.companion_mem i.2) (s i)).trans
    (row_congr _ _ (hu i))

theorem shiftedRows_field :
    IntermediateField.adjoin K (rows (shiftedRows u s) univ) = jetField t :=
  same_rows (shiftedRows_single u hu s) univ

theorem shiftedRows_increments (ord : CompanionIndex t → ℕ) :
    Increments K (shiftedRows u s) ord (relativeDepth ord) :=
  same_increments (shiftedRows_single u hu s) (relativeDepth_increments ord)

local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

theorem shiftedRows_prescribed [Fintype t]
    (hi : AlgebraicIndependent K (jetTuple t)) (ord : CompanionIndex t → ℕ)
    (ho : OrderedHomogeneous ord) (hinj : Function.Injective ord) :
    Increments K (shiftedRows u s) ord jetLength :=
  same_increments (shiftedRows_single u hu s)
    ((increments_iff_lower_bound ord ho hinj).mpr ((prescribed_iff_trdeg t).mp hi).ge)

theorem shiftedRows_basis [Fintype t]
    (hi : AlgebraicIndependent K (jetTuple t)) :
    IsTranscendenceBasis K (initialTuple K (shiftedRows u s) jetLength) :=
  (shiftedRows_prescribed u hu s hi enumeration (ordered_enumeration t)
    (enumeration_injective t)).basis laurentD (enumeration_injective t)
      stable_ratfunc (shiftedRows_step u s)

theorem shiftedRows_independent [Fintype t]
    (hi : AlgebraicIndependent K (jetTuple t)) :
    AlgebraicIndependent K (fun p : JetIndex t => shiftedRows u s p.1 p.2.val) :=
  (shiftedRows_prescribed u hu s hi enumeration (ordered_enumeration t)
    (enumeration_injective t)).independent laurentD (enumeration_injective t)
      stable_ratfunc (shiftedRows_step u s)

end
end BinomialPowerSums.CompanionJets
