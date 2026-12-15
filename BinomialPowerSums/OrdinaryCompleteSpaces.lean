import BinomialPowerSums.OrdinaryCompleteTower
import BinomialPowerSums.PrescribedMixedSpaces

/-!
# Five complete ordinary solution spaces

Take the cubic and quartic, then three arbitrary increasing exponents
starting at five or six. The first two positive rows are available at
all three exponents. Only the last two need any of the higher rows.
The entire alternating cubic and one arbitrary further alternating
space may be retained.
-/

namespace BinomialPowerSums.Coincident.DigitTangent.Triples

open CompanionJets Companions PrimeJet SharedPrime LucasRelations MixedSpaces
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "L" => LaurentSeries ℂ
local notation "K" => field seeds

abbrev FamilyIndex := Fin 2 ⊕ Index ℕ

def ordinaryTag (s : Fin 3 → ℕ) : FamilyIndex → ℕ × ℕ
  | .inl i => (i.val,1)
  | .inr (.inl (n,k)) => (![s 1,s 2] k,n+3)
  | .inr (.inr (i,k)) => (s i,k.val+1)

theorem ordinary_tag_independent (s : Fin 3 → ℕ) (hs : 2 ≤ s 0) (hm : StrictMono s) :
    AlgebraicIndependent K (fun z ↦ series (ordinaryCompanion
      ((ordinaryTag s z).1+3) (ordinaryTag s z).2)) := by
  have hs' (i) : 2 ≤ s i := hs.trans (hm.monotone (Fin.zero_le i))
  have h := tower_with_singletons (fun i ↦ s i + 3) (fun _ ↦ by omega)
    (fun _ _ h ↦ Nat.add_lt_add_right (hm h) 3)
    (fun _ : ℕ ↦ s 1 + 3) (fun _ ↦ s 2 + 3) (fun i ↦ i+3) (fun _ ↦ by omega)
    (fun _ ↦ Nat.add_lt_add_right (hm (by decide : (1:Fin 3) < 2)) 3)
    (fun _ ↦ by omega) (fun _ _ h ↦ Nat.add_right_cancel h)
    (fun i : Fin 2 ↦ i.val + 3) (fun _ ↦ 1) (fun _ ↦ by omega)
    (fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h)) (fun _ ↦ by decide)
    (by
      rintro i (⟨n,k⟩|⟨l,k⟩)
      · have := hs' 1
        have := hs' 2
        fin_cases k <;> simp [powers,choice] <;> omega
      · have := hs' l
        simp [powers]
        omega)
  convert h using 1
  funext z
  rcases z with i | (⟨n,k⟩|⟨l,k⟩)
  · rfl
  · fin_cases k <;> rfl
  · rfl

abbrev SignedIndex (a : ℕ) := {j : Fin (Label.alternating (a+1)).width // 0 < j.val}

def familyTag (s : Fin 3 → ℕ) (a : ℕ) : SignedIndex a ⊕ FamilyIndex → Label × ℕ
  | .inl j => (.alternating (a+1),j.val.val)
  | .inr i => (.ordinary (ordinaryTag s i).1,(ordinaryTag s i).2)

theorem tag_independent (s : Fin 3 → ℕ) (hs : 2 ≤ s 0) (hm : StrictMono s) (a : ℕ) :
    AlgebraicIndependent K (fun z ↦ entry (familyTag s a z)) := by
  have h := append_alternating (fun _ : SignedIndex a ↦ a+1) Subtype.val
    (fun j ↦ (Label.alternating (a+1)).companion j.val)
    (ordinary_tag_independent s hs hm)
    (fun i ↦ ⟨(ordinaryTag s i).1+2,(ordinaryTag s i).2,0,rfl⟩)
    (fun i ↦ companion_row _ i.val) (fun i ↦ i.property)
    (fun _ _ h ↦ Subtype.ext (Fin.ext h))
  convert h using 1
  funext z
  cases z <;> rfl

private theorem ordinary_coverage (s : Fin 3 → ℕ) (hl : s 0 ≤ 3) (i : Fin 3)
    (j : Fin (Label.ordinary (s i)).width) (hj : 0 < j.val) :
    (s i,j.val) ∈ Set.range (ordinaryTag s) := by
  by_cases h : j.val ≤ 2
  · exact ⟨.inr (.inr (i,⟨j.val-1,by omega⟩)), Prod.ext rfl (Nat.sub_add_cancel hj)⟩
  have hi : i ≠ 0 := by
    intro he
    subst i
    have := j.isLt
    change j.val < (s 0+4)/2 at this
    omega
  fin_cases i
  · contradiction
  · exact ⟨.inr (.inl (j.val-3,0)),Prod.ext rfl (Nat.sub_add_cancel (by omega : 3 ≤ j.val))⟩
  · exact ⟨.inr (.inl (j.val-3,1)),Prod.ext rfl (Nat.sub_add_cancel (by omega : 3 ≤ j.val))⟩

/-- Every subfamily of these seven full spaces is admitted. Ordinary
labels use the shift by three, so the smallest of the upper triple
has actual exponent five or six. -/
theorem space_of_family {ι : Type} {F : ι → Label} (s : Fin 3 → ℕ)
    (hs : 2 ≤ s 0) (hl : s 0 ≤ 3) (hm : StrictMono s) (a : ℕ)
    (hi : Function.Injective F)
    (hf : ∀ i, F i = .ordinary 0 ∨ F i = .ordinary 1 ∨
      (∃ k, F i = .ordinary (s k)) ∨ F i = .alternating 0 ∨ F i = .alternating (a+1)) :
    SpaceIndependent F := by
  apply space_of_entries (familyTag s a) (tag_independent s hs hm a) hi
  intro i
  rcases hf i with h|h|⟨k,h⟩|h|h <;> rw [h] <;> intro j hj
  · have he : j.val = 1 := by have := j.isLt; change j.val < 2 at this; omega
    exact ⟨.inr (.inl 0), Prod.ext rfl he.symm⟩
  · have he : j.val = 1 := by have := j.isLt; change j.val < 2 at this; omega
    exact ⟨.inr (.inl 1), Prod.ext rfl he.symm⟩
  · obtain ⟨z,hz⟩ := ordinary_coverage s hl k j hj
    exact ⟨.inr z,congrArg (fun p : ℕ × ℕ ↦ (Label.ordinary p.1,p.2)) hz⟩
  · have := j.isLt
    change j.val < 1 at this
    omega
  · exact ⟨.inl ⟨j,hj⟩,rfl⟩

/-- All ordinary solution spaces from exponent three through seven. -/
theorem through_seven : SpaceIndependent (fun i : Fin 5 ↦ Label.ordinary i.val) := by
  apply space_of_family (fun i ↦ i.val+2) (by decide) (by decide)
    (fun _ _ h ↦ Nat.add_lt_add_right h 2) 0
  · exact fun _ _ h ↦ Fin.ext (Label.ordinary.inj h)
  intro i
  by_cases h : i.val < 2
  · have h' : i.val = 0 ∨ i.val = 1 := by omega
    exact h'.elim (fun h ↦ .inl (congrArg Label.ordinary h))
      (fun h ↦ .inr (.inl (congrArg Label.ordinary h)))
  exact .inr (.inr (.inl ⟨⟨i.val-2,by omega⟩,congrArg Label.ordinary
    (Nat.sub_add_cancel (by omega : 2 ≤ i.val)).symm⟩))

theorem through_seven_card :
    Fintype.card (Σ i : Fin 5, Fin (Label.ordinary i.val).width) = 14 := by decide

end
end BinomialPowerSums.Coincident.DigitTangent.Triples
