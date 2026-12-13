import BinomialPowerSums.LucasFamilySpaces
import BinomialPowerSums.SharedPrimeMixed

/-! # Joint independence of four solution spaces

The two ordinary exponents may contribute positive companions of the
same index. Their joint independence follows from the two-block
prime argument. The alternating family can supply one arbitrary
exponent and the cubic, whose only companion in the basis is the seed.
-/

namespace BinomialPowerSums.LucasRelations

open CompanionJets Companions PrimeJet PrimeJet.SharedPrime Set AperySpace FactorCriterion
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

variable {ι : Type} {F : ι → Label}

/-- A simultaneous infinite family. Include every seed and two ordinary
exponents at each positive index, together with any alternating rows
whose positive indices are distinct. The ordinary exponents may vary
from one index to the next. -/
theorem seeds_and_towers (A : ι → ℕ) (J : ∀ i, Fin (Label.alternating (A i)).width)
    (V : ι → ℕ → ℚ) (S T : ℕ → ℕ)
    (hs : ∀ i, 2 ≤ S i) (hst : ∀ i, S i < T i)
    (hV : ∀ i, Row (.alternating (A i)) (J i) (V i))
    (hpos : ∀ i, 0 < (J i).val) (hdist : Function.Injective (fun i ↦ (J i).val)) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (fun i ↦ series (V i)) (paired S T))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply seeds_independent.sumElim_of_tower (S := field seeds) _
    (paired_and_alternating A J V S T hs hst hV hpos hdist)
  rintro _ ⟨f,rfl⟩
  have hm : series (f.companion f.seedIndex) ∈ field seeds :=
    IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩
  exact ⟨⟨_,hm⟩,rfl⟩

private def entry : Label × ℕ → LaurentSeries ℂ
  | (.ordinary s,j) => series (ordinaryCompanion (s+3) j)
  | (.alternating u,j) => series (alternatingCompanion (u+3) j)

private theorem entry_eq (f : Label) (j : Fin f.width) :
    entry (f,j.val) = series (f.companion j) := by cases f <;> rfl

private theorem space_of_entries {κ : Type} (A : κ → Label × ℕ)
    (ha : AlgebraicIndependent (field seeds) (fun k ↦ entry (A k)))
    (hi : Function.Injective F)
    (hr : ∀ i, ∀ j : Fin (F i).width, 0 < j.val → (F i,j.val) ∈ Set.range A) :
    SpaceIndependent F := by
  apply space_of_positive hi
  have hm (i : PositiveRows F) : ∃ k, A k = (F i.val.1,i.val.2.val) :=
    hr _ _ i.property
  choose e he using hm
  have he' : Function.Injective e := by
    rintro ⟨⟨a,i⟩,ha⟩ ⟨⟨b,j⟩,hb⟩ h
    have hp := congrArg A h
    rw [he,he] at hp
    have hab : a = b := hi (congrArg Prod.fst hp)
    subst b
    have hij : i = j := Fin.ext (congrArg Prod.snd hp)
    subst j
    rfl
  have hh := ha.comp e he'
  simpa only [Function.comp_def,he,entry_eq] using hh

private abbrev Later (u : ℕ) := {i : Fin (Label.alternating u).width // 0 < i.val}

private def rows (s t u : ℕ) : Later u ⊕ (Σ _ : ℕ, Fin 2) → Label × ℕ
  | .inl i => (.alternating u,i.val.val)
  | .inr ⟨j,b⟩ => (.ordinary (![s,t] b),j+1)

private theorem rows_independent (s t u : ℕ) (hst : s < t) :
    AlgebraicIndependent (field seeds) (fun i ↦ entry (rows s t u i)) := by
  have h := two_ordinary_and_alternating (fun _ : Later u ↦ u) (fun i ↦ i.val)
    (by omega : 2 ≤ s+2) (by omega : s+2 < t+2)
    (fun i ↦ i.property) (fun _ _ he ↦ Subtype.ext (Fin.ext he))
  convert h using 1
  funext i
  rcases i with a|⟨j,b⟩
  · rfl
  · fin_cases b <;> rfl

/-- Choose any subfamily of two distinct ordinary labels and two
alternating labels, one of which is the alternating cube. -/
theorem space_of_four (s t u : ℕ) (hst : s < t) (hi : Function.Injective F)
    (hf : ∀ i, F i = .ordinary s ∨ F i = .ordinary t ∨
      F i = .alternating u ∨ F i = .alternating 0) : SpaceIndependent F := by
  apply space_of_entries (rows s t u) (rows_independent s t u hst) hi
  intro i
  rcases hf i with h|h|h|h <;> rw [h] <;> intro j hj
  · exact ⟨.inr ⟨j.val-1,0⟩,Prod.ext rfl (Nat.sub_add_cancel hj)⟩
  · exact ⟨.inr ⟨j.val-1,1⟩,Prod.ext rfl (Nat.sub_add_cancel hj)⟩
  · exact ⟨.inl ⟨j,hj⟩,rfl⟩
  · have hlt : j.val < 1 := j.isLt
    omega

/-- The two ordinary labels and an alternating label. -/
def twoMixed (s t u : ℕ) : Fin 3 → Label := ![.ordinary s,.ordinary t,.alternating u]

/-- The two ordinary labels, an alternating label and the alternating cube. -/
def twoMixedDixon (s t u : ℕ) : Fin 4 → Label :=
  ![.ordinary s,.ordinary t,.alternating u,.alternating 0]

theorem twoMixed_independent (s t u : ℕ) (hst : s ≠ t) :
    SpaceIndependent (twoMixed s t u) := by
  have hi : Function.Injective (twoMixed s t u) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [twoMixed,hst,hst.symm]
  rcases lt_or_gt_of_ne hst with h|h
  · apply space_of_four s t u h hi
    intro i
    fin_cases i <;> simp [twoMixed]
  · apply space_of_four t s u h hi
    intro i
    fin_cases i <;> simp [twoMixed]

theorem twoMixedDixon_independent (s t u : ℕ) (hst : s ≠ t) (hu : 0 < u) :
    SpaceIndependent (twoMixedDixon s t u) := by
  have hi : Function.Injective (twoMixedDixon s t u) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [twoMixedDixon,hst,hst.symm,hu.ne',Ne.symm hu.ne']
  rcases lt_or_gt_of_ne hst with h|h
  · apply space_of_four s t u h hi
    intro i
    fin_cases i <;> simp [twoMixedDixon]
  · apply space_of_four t s u h hi
    intro i
    fin_cases i <;> simp [twoMixedDixon]

/-- Any pair of distinct ordinary exponents. -/
theorem ordinary_spaces_independent (s t : ℕ) (hst : s ≠ t) :
    SpaceIndependent ![Label.ordinary s,Label.ordinary t] := by
  have hi : Function.Injective ![Label.ordinary s,Label.ordinary t] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hst,hst.symm]
  rcases lt_or_gt_of_ne hst with h|h
  · apply space_of_four s t 0 h hi
    intro i
    fin_cases i <;> simp
  · apply space_of_four t s 0 h hi
    intro i
    fin_cases i <;> simp

/-- Explicit four-space instance for arbitrary representatives of arbitrary
rational solution bases of independently chosen minimal recurrences. -/
theorem four_minimal_recurrences (s t u : ℕ) (hst : s ≠ t) (hu : 0 < u)
    (Q : ∀ k, Fin ((twoMixedDixon s t u k).width+1) → RatFunc ℂ)
    (hl : ∀ k, Q k (Fin.last _) ≠ 0) (hf : ∀ k, Ann (Q k) (twoMixedDixon s t u k).source)
    (B : ∀ k, Module.Basis (Fin (twoMixedDixon s t u k).width) ℚ (rationalSolutions (Q k)))
    (U : ∀ k, Fin (twoMixedDixon s t u k).width → ℕ → ℚ)
    (hU : ∀ k i, (U k i : SequenceGerm) = (B k i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ k, Fin (twoMixedDixon s t u k).width ↦ series (U i.1 i.2)) :=
  (twoMixedDixon_independent s t u hst hu).minimal Q hl hf B U hU

end
end BinomialPowerSums.LucasRelations
