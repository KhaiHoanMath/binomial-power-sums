import BinomialPowerSums.JetOrbitTransport
import BinomialPowerSums.CompanionJetsCount

/-!
# Upper bounds in an interleaved enumeration

The derivative field of the preceding rows of a single label embeds
in the field of all predecessors when the ordering respects the
indices within that label. Thus singleton upper bounds apply even
when infinitely many other exponents are included.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
variable {t : Set Label}

/-- The homogeneous rows of a given label are adjoined in increasing
order. Rows from other labels can be interleaved arbitrarily. -/
def OrderedHomogeneous (ord : CompanionIndex t → ℕ) : Prop :=
  ∀ f : t, ∀ i j : Fin f.val.width, i < j → j.val < f.val.homogeneous →
    ord ⟨f,i⟩ < ord ⟨f,j⟩

theorem ordered_enumeration (t : Set Label) :
    OrderedHomogeneous (enumeration (t := t)) :=
  fun _ _ _ hij _ => Nat.pair_lt_pair_right _ hij

def isolate (i : CompanionIndex t) : CompanionIndex {i.1.val} :=
  ⟨⟨i.1.val,rfl⟩,i.2⟩

theorem earlier_le (ord : CompanionIndex t → ℕ) (ho : OrderedHomogeneous ord)
    (i : CompanionIndex t) (hj : i.2.val < i.1.val.homogeneous) :
    previous K derivatives singletonOrder (isolate i) ≤ previous K derivatives ord i := by
  obtain ⟨⟨f,hf⟩,j⟩ := i
  apply IntermediateField.adjoin.mono
  rintro _ ⟨⟨⟨g,hg⟩,k⟩,hk,l,rfl⟩
  have he : g = f := hg
  subst g
  change Fin f.width at k j
  change k.val < j.val at hk
  exact ⟨⟨⟨f,hf⟩,k⟩,ho ⟨f,hf⟩ k j hk hj,l,rfl⟩

theorem relativeDepth_le_singleton (ord : CompanionIndex t → ℕ) (ho : OrderedHomogeneous ord)
    (i : CompanionIndex t) (hj : i.2.val < i.1.val.homogeneous) :
    relativeDepth ord i ≤ relativeDepth singletonOrder (isolate i) := by
  exact relativeDepth_antitone ord i rfl (earlier_le ord ho i hj)

theorem total_prescribed (t : Set Label) [Fintype t] :
    (∑ i : CompanionIndex t, jetLength i) = ∑ f : t, f.val.contribution := by
  rw [Fintype.sum_sigma]
  simp only [jetLength, Label.total_depth]

end
end BinomialPowerSums.CompanionJets
