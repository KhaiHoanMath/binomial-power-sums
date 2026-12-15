import BinomialPowerSums.JetAffineSingletonMixedTails
import BinomialPowerSums.JetAffineSingletonMixedRank
import BinomialPowerSums.JetAffineSingletonIncrements

/-!
# Successive derivatives of arbitrary rational observations

At each step take the difference of the projected degrees before
and after the new observation. This many consecutive derivatives
form an independent block. The statement allows repeated observations,
arbitrary changes of finite prefixes and independently chosen shifts.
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


namespace GermJets

open RationalGermDerivativeFields SeedMixture Module Filter

local notation "G" => Submodule ℚ SequenceGerm

attribute [local instance] tailsBase tailsModule tailsTower
open QuarticRepresentativeDerivativeFields (subfamily subfamily_field through_rows
  relative_trdeg_of_restrictScalars)

local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {t : Set Label} [Fintype t] {I : Type}
    (u : t → I → ℕ → ℚ)
    (hu : ∀ f i, (u f i : SequenceGerm) ∈ f.val.solutions)
    (hg : ∀ f : t, f.val.classicalImage)
    (hj : AlgebraicIndependent K (jetTuple t))
    (ord : I → ℕ) (hi : Function.Injective ord)

def atRows (s : Set I) := projectionDegree (fun f => subfamily (u f) s)

def mixedLength (i : I) := atRows u {j | ord j ≤ ord i} - atRows u {j | ord j < ord i}

include hu hg hj

theorem atRows_trdeg (s : Set I) [Fintype s] :
    Algebra.trdeg K (field (subfamily (observation u) s)) = ↑(atRows u s) :=
  mixed_rank (fun f => subfamily (u f) s) (fun f j => hu f j.val) hg hj

include hi

theorem mixed_increments :
    Increments K (fun j => jet (observation u j)) ord (mixedLength u ord) := by
  intro i
  let : Fintype {j | ord j < ord i} := Fintype.ofInjective
    (fun j : {j | ord j < ord i} => (⟨ord j.val,j.prop⟩ : Fin (ord i)))
    (fun _ _ h => Subtype.ext (hi (congrArg Fin.val h)))
  let : Fintype {j | ord j ≤ ord i} := Fintype.ofInjective
    (fun j : {j | ord j ≤ ord i} => (⟨ord j.val,Nat.lt_succ_of_le j.prop⟩ : Fin (ord i+1)))
    (fun _ _ h => Subtype.ext (hi (congrArg Fin.val h)))
  let E := previous K (fun j => jet (observation u j)) ord i
  let T : IntermediateField E L := IntermediateField.adjoin E (range (jet (observation u i)))
  have hE : Algebra.trdeg K E = atRows u {j | ord j < ord i} := by
    change Algebra.trdeg K (IntermediateField.adjoin K
      (rows (fun j => jet (observation u j)) {j | ord j < ord i})) = _
    rw [← subfamily_field]
    exact atRows_trdeg u hu hg hj _
  have he : T.restrictScalars K = field (subfamily (observation u) {j | ord j ≤ ord i}) := by
    rw [subfamily_field,through_rows (observation u) ord hi i,← IntermediateField.adjoin_adjoin_left]
    rfl
  have hT : Algebra.trdeg K (T.restrictScalars K) = atRows u {j | ord j ≤ ord i} := by
    rw [he]
    exact atRows_trdeg u hu hg hj _
  exact relative_trdeg_of_restrictScalars (R := K) (A := L) E T hE hT

theorem shifted_mixed_increments (s : I → ℕ) :
    Increments K (tail (observation u) s) ord (mixedLength u ord) := by
  refine same_increments ?_ (mixed_increments u hu hg hj ord hi)
  intro i
  exact mixed_tail (fun f : t => f.val) Subtype.val_injective
    (fun f => u f i) (fun f => hu f i) (s i)

theorem mixed_basis (s : I → ℕ) :
    IsTranscendenceBasis K (initialTuple K (tail (observation u) s) (mixedLength u ord)) :=
  (shifted_mixed_increments u hu hg hj ord hi s).enumerated_basis laurentD hi
    stable_ratfunc (tail_deriv _ s)

theorem mixed_independent (s : I → ℕ) :
    AlgebraicIndependent K
      (fun p : Σ i, Fin (mixedLength u ord i) => tail (observation u) s p.1 p.2.val) :=
  CompanionJets.Increments.independent («K» := K) («L» := L)
    (y := tail (observation u) s) (ord := ord) (s := mixedLength u ord) («D» := laurentD)
    (shifted_mixed_increments u hu hg hj ord hi s) hi stable_ratfunc (tail_deriv _ s)

end GermJets

end
end BinomialPowerSums.CompanionJets
