import BinomialPowerSums.CompleteMixedWide

/-!
# Thirteen full recurrence spaces

The two ordinary exponents extending the cubic through the sextic may
be chosen anywhere in seven through twelve. The two alternating
exponents beyond the seventh are unbounded.
-/

namespace BinomialPowerSums.CompleteMixed

open Coincident DigitTangent MixedSpaces CompanionJets Companions PrimeJet LucasRelations Samples
open scoped LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

private theorem positions_ordinary (a b u v i : ℕ)
    (hi : i ≤ 3 ∨ i+3 = a ∨ i+3 = b) (hab : a < b) (hb : b ≤ 12)
    (j : Fin (Label.ordinary i).width) (hj : 0 < j.val) :
    (Label.ordinary i,j.val) ∈ Set.range (wideTag a b u v) := by
  have hw : j.val < (i+4)/2 := j.isLt
  by_cases hl : i < 2
  · have he : j.val = 1 := by omega
    exact ⟨.inr (.inl (.inl ⟨i,hl⟩)),Prod.ext
      (congrArg Label.ordinary (Nat.add_sub_cancel i 3)) he.symm⟩
  by_cases hm : j.val ≤ 2
  · have hs : ∃ m, powers m = i+3 := by
      by_cases h : i=2
      · exact ⟨none, by simp [powers,h]⟩
      exact ⟨some ⟨i-3,by omega⟩,by simp [powers]; omega⟩
    obtain ⟨m,hp⟩ := hs
    have hh : j.val = 1 ∨ j.val = 2 := by omega
    rcases hh with h|h
    · exact ⟨.inr (.inl (.inr (.inr (m,false)))),Prod.ext
        (congrArg Label.ordinary (show powers m-3 = i by omega)) h.symm⟩
    · exact ⟨.inr (.inl (.inr (.inr (m,true)))),Prod.ext
        (congrArg Label.ordinary (show powers m-3 = i by omega)) h.symm⟩
  have he : j.val-3+3 = j.val := by omega
  rcases hi with h|h|h
  · omega
  · exact ⟨.inr (.inl (.inr (.inl (j.val-3,0)))),Prod.ext
      (congrArg Label.ordinary (show a-3 = i by omega)) he⟩
  · exact ⟨.inr (.inl (.inr (.inl (j.val-3,1)))),Prod.ext
      (congrArg Label.ordinary (show b-3 = i by omega)) he⟩

private theorem positions_signed (a b u v i : ℕ) (hi : i ≤ 4 ∨ i = u+2 ∨ i = v+2)
    (j : Fin (Label.alternating i).width) (hj : 0 < j.val) :
    (Label.alternating i,j.val) ∈ Set.range (wideTag a b u v) := by
  obtain ⟨z,hz⟩ := signed (fun _ ↦ 2) u v i hi j hj
  rcases z with ⟨n,k⟩|(z|z)
  · exact ⟨.inl (n,k),hz⟩
  · simp [positions] at hz
  · exact ⟨.inr (.inr z),hz⟩

def WideCovered (a b u v : ℕ) : Label → Prop
  | .ordinary i => i ≤ 3 ∨ i+3 = a ∨ i+3 = b
  | .alternating i => i ≤ 4 ∨ i = u+2 ∨ i = v+2

theorem wide_spaces {ι : Type} {F : ι → Label} (a b u v : ℕ)
    (ha : 5 ≤ a) (hab : a < b) (hb : b ≤ 12) (huv : u < v)
    (hi : Function.Injective F) (hf : ∀ i, WideCovered a b u v (F i)) :
    SpaceIndependent F := by
  apply space_of_entries (wideTag a b u v) (wide_independent a b u v ha hab huv) hi
  intro i
  have h := hf i
  cases he : F i with
  | ordinary t => exact positions_ordinary a b u v t (by rw [he] at h; exact h) hab hb
  | alternating t => exact positions_signed a b u v t (by rw [he] at h; exact h)

def list37 : Fin 6 ⊕ Fin 7 → Label :=
  Sum.elim (fun i ↦ .ordinary i.val) (fun i ↦ .alternating i.val)

theorem count37 : Fintype.card (Σ i, Fin (list37 i).width) = 37 := by decide

theorem thirty_seven : SpaceIndependent list37 := by
  apply wide_spaces 7 8 3 4 (by decide) (by decide) (by decide) (by decide)
  · rintro (i|i) (j|j) h <;> simp [list37] at h ⊢ <;> exact Fin.ext h
  rintro (i|i) <;> simp [list37,WideCovered] <;> omega

end
end BinomialPowerSums.CompleteMixed
