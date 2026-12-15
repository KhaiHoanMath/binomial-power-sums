import BinomialPowerSums.JetExtensionInfinite
import BinomialPowerSums.JetExtensionMixtures

/-!
# A simultaneous basis for arbitrary sets of labels with a prescribed beginning

Place the four completely calculated families first in the ordering.
For any selection of labels, including the whole infinite family, this
preserves each calculated relative degree. The other rows contribute
their actual relative degrees with respect to the displayed ordering.
-/

namespace BinomialPowerSums.JetExtension

open CompanionJets
open scoped LaurentSeries RatFunc Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

local notation "K" => RatFunc ℂ
variable {s : Set Label}

/-- The existing pairing order, with the four solved families moved first. -/
def priority (i : CompanionIndex s) : ℕ :=
  if i.1.val ∈ labels then enumeration i else 25 + enumeration i

private theorem before (i : CompanionIndex s) :
    priority i < 25 ↔ i.1.val ∈ labels := by
  unfold priority
  split
  next hi =>
    refine iff_of_true ?_ hi
    obtain ⟨⟨l,hl⟩,j⟩ := i
    change Nat.pair (labelNumber l) j.val < 25
    rcases show l = .ordinary 2 ∨ l = .ordinary 0 ∨ l = .ordinary 1 ∨ l = .alternating 0
      from hi with rfl|rfl|rfl|rfl
    · change Fin 3 at j
      fin_cases j
      · exact (by decide : Nat.pair 4 0 < 25)
      · exact (by decide : Nat.pair 4 1 < 25)
      · exact (by decide : Nat.pair 4 2 < 25)
    · change Fin 2 at j
      fin_cases j
      · exact (by decide : Nat.pair 0 0 < 25)
      · exact (by decide : Nat.pair 0 1 < 25)
    · change Fin 2 at j
      fin_cases j
      · exact (by decide : Nat.pair 2 0 < 25)
      · exact (by decide : Nat.pair 2 1 < 25)
    · change Fin 1 at j
      fin_cases j
      exact (by decide : Nat.pair 1 0 < 25)
  next hi => exact iff_of_false (by omega) hi

theorem priority_injective (s : Set Label) :
    Function.Injective (priority (s := s)) := by
  intro i j h
  have he : i.1.val ∈ labels ↔ j.1.val ∈ labels := by rw [← before,← before,h]
  apply enumeration_injective s
  unfold priority at h
  rw [he] at h
  split at h
  · exact h
  · exact Nat.add_left_cancel h

/-- The row degree of any of the eight low-exponent companions is exact
even if the chosen field contains every other family. -/
theorem priority_length (i : CompanionIndex s) (hi : i.1.val ∈ labels) :
    relativeDepth priority i = jetLength i := by
  let a : CompanionIndex (s ∩ labels) := ⟨⟨i.1.val,i.1.property,hi⟩,i.2⟩
  have he : previous K derivatives priority i = previous K derivatives priority a := by
    unfold previous
    congr 1
    ext x
    constructor
    · rintro ⟨j,hj,k,hk⟩
      have hj' : priority j < priority i := hj
      have hc := (before j).mp (hj'.trans ((before i).mpr hi))
      exact ⟨⟨⟨j.1.val,j.1.property,hc⟩,j.2⟩,hj',k,hk⟩
    · rintro ⟨j,hj,k,hk⟩
      exact ⟨⟨⟨j.1.val,j.1.property.1⟩,j.2⟩,hj,k,hk⟩
  have hd : relativeDepth priority i = relativeDepth priority a := by
    unfold relativeDepth
    dsimp only
    rw [he]
    rfl
  exact hd.trans (relative_lengths Set.inter_subset_right _ (priority_injective _) a)

/-- Explicit lengths for the four known labels, and actual relative
degrees in the remaining rows. -/
def basisLength (i : CompanionIndex s) : ℕ :=
  if i.1.val ∈ labels then jetLength i else relativeDepth priority i

theorem basisLength_eq_relative (s : Set Label) :
    basisLength (s := s) = relativeDepth priority := by
  funext i
  unfold basisLength
  split
  next hi => exact (priority_length i hi).symm
  next => rfl

theorem global_steps (s : Set Label) :
    Increments K (derivatives (t := s)) priority basisLength := by
  rw [basisLength_eq_relative]
  exact relativeDepth_increments _

local instance globalJetAlgebra (E : IntermediateField K (LaurentSeries ℂ)) : Algebra K E :=
  E.toSubalgebra.algebra

theorem global_basis (s : Set Label) :
    IsTranscendenceBasis K (initialTuple K (derivatives (t := s)) basisLength) := by
  rw [basisLength_eq_relative]
  exact relative_basis s priority (priority_injective s)

theorem global_independent (s : Set Label) :
    AlgebraicIndependent K (fun p : Σ i : CompanionIndex s, Fin (basisLength i) =>
      derivatives p.1 p.2.val) := by
  let : CharZero (LaurentSeries ℂ) := charZero_of_injective_algebraMap
    (algebraMap ℂ (LaurentSeries ℂ)).injective
  exact (global_steps s).independent laurentD (priority_injective s) stable_ratfunc
    (fun _ k => laurentD_jet _ k)

end
end BinomialPowerSums.JetExtension
