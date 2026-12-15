import BinomialPowerSums.JetAffineSingletonRank
import BinomialPowerSums.QuarticRepresentativeDerivativeTower

/-!
# Exact derivative increments for arbitrary lists of solution germs

The lists can be finite or countable. The length in any one row is
the difference of two integers calculated from the germ spans. Each
row can start at an arbitrary derivative independently of the others.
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

variable {I : Type} (f : Label) (u : I → ℕ → ℚ)
    (hu : ∀ i, (u i : SequenceGerm) ∈ f.solutions) (hg : f.classicalImage)
    (ord : I → ℕ) (hi : Function.Injective ord)

def length (i : I) := degree f (subfamily u {j | ord j ≤ ord i}) -
    degree f (subfamily u {j | ord j < ord i})

def tail (s : I → ℕ) (i : I) (j : ℕ) := jet (u i) (s i + j)

theorem tail_deriv (s : I → ℕ) (i : I) (j : ℕ) :
    laurentD (tail u s i j) = tail u s i (j+1) := laurentD_jet (u i) _

include hu hg hi

theorem increments : Increments K (fun i => jet (u i)) ord (length f u ord) := by
  intro i
  let : Fintype {j | ord j < ord i} := Fintype.ofInjective
    (fun j : {j | ord j < ord i} => (⟨ord j.val,j.prop⟩ : Fin (ord i)))
    (fun _ _ h => Subtype.ext (hi (congrArg Fin.val h)))
  let : Fintype {j | ord j ≤ ord i} := Fintype.ofInjective
    (fun j : {j | ord j ≤ ord i} => (⟨ord j.val,Nat.lt_succ_of_le j.prop⟩ : Fin (ord i+1)))
    (fun _ _ h => Subtype.ext (hi (congrArg Fin.val h)))
  let E := previous K (fun j => jet (u j)) ord i
  let T : IntermediateField E L := IntermediateField.adjoin E (range (jet (u i)))
  have hE : Algebra.trdeg K E = degree f (subfamily u {j | ord j < ord i}) := by
    change Algebra.trdeg K (IntermediateField.adjoin K
      (rows (fun j => jet (u j)) {j | ord j < ord i})) = _
    rw [← subfamily_field]
    exact rank_formula _ _ (fun j => hu j.val) hg
  have he : T.restrictScalars K = field (subfamily u {j | ord j ≤ ord i}) := by
    rw [subfamily_field,through_rows u ord hi i,← IntermediateField.adjoin_adjoin_left]
    rfl
  have hT : Algebra.trdeg K (T.restrictScalars K) = degree f
      (subfamily u {j | ord j ≤ ord i}) := by
    rw [he]
    exact rank_formula _ _ (fun j => hu j.val) hg
  exact relative_trdeg_of_restrictScalars (R := K) (A := L) E T hE hT

theorem shifted_increments (s : I → ℕ) :
    Increments K (tail u s) ord (length f u ord) :=
  same_increments (fun i => row_tail f (u i) (hu i) (s i)) (increments f u hu hg ord hi)

theorem shifted_basis (s : I → ℕ) :
    IsTranscendenceBasis K (initialTuple K (tail u s) (length f u ord)) :=
  (shifted_increments f u hu hg ord hi s).enumerated_basis laurentD hi stable_ratfunc
    (tail_deriv u s)

theorem shifted_independent (s : I → ℕ) :
    AlgebraicIndependent K (fun p : Σ i, Fin (length f u ord i) => tail u s p.1 p.2.val) :=
  CompanionJets.Increments.independent («K» := K) («L» := L)
    (y := tail u s) (ord := ord) (s := length f u ord) («D» := laurentD)
    (shifted_increments f u hu hg ord hi s) hi stable_ratfunc (tail_deriv u s)

end GermJets

end
end BinomialPowerSums.CompanionJets
