import BinomialPowerSums.SignedFreedomSchedule
import BinomialPowerSums.PrescribedMixedSpaces

/-!
# Complete alternating solution spaces

The normalized alternating spaces at exponents three through seven
and any two larger prescribed exponents admit simultaneous arbitrary
rational solution bases. The argument includes every intermediate
index and allows finite changes in any of the representatives.
-/

namespace BinomialPowerSums.SignedFreedom

open CompanionJets Companions PrimeJet LucasRelations AperySpace FactorCriterion
  Coincident.MixedSpaces
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Every positive companion at the indicated exponents. -/
def complete (a b : ℕ) : Set (ℕ × ℕ) :=
  {z | 0 < z.2 ∧ z.2 < z.1/2 ∧ (z.1 ≤ 7 ∨ z.1=a ∨ z.1=b)}

theorem schedule_complete (a b : ℕ) : Schedule (complete a b) := by
  refine ⟨fun r k hk => ⟨hk.1,hk.2.1⟩,fun k h₂ => ⟨a,b,?_⟩⟩
  rintro r hk ⟨l,hkl,hl⟩
  simp only [complete,Set.mem_ofPred_eq] at hk hl
  omega

theorem space_of_schedule {ι : Type} {e : ι → ℕ} (he : Function.Injective e)
    {S : Set (ℕ × ℕ)} (h : Schedule S)
    (hc : ∀ i k, 0 < k → k < (e i+3)/2 → (e i+3,k) ∈ S) :
    SpaceIndependent (fun i => Label.alternating (e i)) := by
  let A := fun z : S => (Label.alternating (z.val.1-3),z.val.2)
  have ha : AlgebraicIndependent (field seeds) (fun z => entry (A z)) := by
    convert signed_schedule h using 1
    funext z
    have hw := h.1 _ _ z.property
    change series (alternatingCompanion (z.val.1-3+3) z.val.2) = _
    have bound (r k : ℕ) (h : 0 < k ∧ k < r/2) : 3 ≤ r := by omega
    have hr : 3 ≤ z.val.1 := bound _ _ hw
    rw [Nat.sub_add_cancel hr]
  apply space_of_entries A ha (fun _ _ h => he (Label.alternating.inj h))
  intro i j hj
  refine ⟨⟨(e i+3,j.val),hc i _ hj j.isLt⟩,?_⟩
  simp [A]

/-- The exponents are `e i + 3`. Only two distinct labels may exceed
seven, and these two may have arbitrarily large width. -/
theorem complete_spaces {ι : Type} (e : ι → ℕ) (he : Function.Injective e)
    (a b : ℕ) (h : ∀ i,e i + 3 ≤ 7 ∨ e i + 3 = a ∨ e i + 3 = b) :
    SpaceIndependent (fun i => Label.alternating (e i)) :=
  space_of_schedule he (schedule_complete a b) (fun i _ hk hw => ⟨hk,hw,h i⟩)

/-- The seven consecutive alternating labels use actual exponents
three through nine. -/
def labels : Fin 7 → Label := fun i => Label.alternating i.val

theorem through_nine : SpaceIndependent labels :=
  complete_spaces (fun i : Fin 7 => i.val) Fin.val_injective 8 9 (fun i => by omega)

theorem through_nine_card :
    Fintype.card (Σ i : Fin 7, Fin (labels i).width) = 19 := by decide

theorem minimal_recurrences {ι : Type} [Finite ι]
    (e : ι → ℕ) (he : Function.Injective e)
    (a b : ℕ) (h : ∀ i,e i + 3 ≤ 7 ∨ e i + 3 = a ∨ e i + 3 = b)
    (Q : ∀ k,Fin ((Label.alternating (e k)).width+1) → RatFunc ℂ)
    (hl : ∀ k,Q k (Fin.last _) ≠ 0)
    (hf : ∀ k,Ann (Q k) (Label.alternating (e k)).source)
    (B : ∀ k,Module.Basis (Fin (Label.alternating (e k)).width) ℚ (rationalSolutions (Q k)))
    (U : ∀ k,Fin (Label.alternating (e k)).width → ℕ → ℚ)
    (hU : ∀ k i,(U k i : SequenceGerm)=(B k i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ k,Fin (Label.alternating (e k)).width => series (U i.1 i.2)) :=
  (complete_spaces e he a b h).minimal Q hl hf B U hU

end
end BinomialPowerSums.SignedFreedom
