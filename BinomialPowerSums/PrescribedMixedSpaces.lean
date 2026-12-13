import BinomialPowerSums.PrescribedMixedTower

/-!
# Eight complete prescribed solution spaces

The ordinary cubic and quartic, two arbitrary distinct higher ordinary
exponents, the alternating cubic and quartic, and two arbitrary distinct
higher alternating exponents have jointly independent complete rational
solution bases. The proof restricts an explicit infinite mixed tower;
spare slots beyond a recurrence's width are filled by larger exponents.
-/

namespace BinomialPowerSums.Coincident.MixedSpaces

open CompanionJets Companions PrimeJet LucasRelations AperySpace FactorCriterion
open PrescribedMixed
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false

def ordinaryLeft (s t i : ℕ) : ℕ :=
  if i+2 < (s+6)/2 then s+2 else if i+2 < (t+6)/2 then t+2 else 2*i+2

def ordinaryRight (s t i : ℕ) : ℕ :=
  if i+2 < (s+6)/2 then t+2 else if i+2 < (t+6)/2 then t+3 else 2*i+3

def alternatingLeft (u v i : ℕ) : ℕ :=
  if i+2 < (u+5)/2 then u+1 else if i+2 < (v+5)/2 then v+1 else 2*i+2

def alternatingRight (u v i : ℕ) : ℕ :=
  if i+2 < (u+5)/2 then v+1 else if i+2 < (v+5)/2 then v+2 else 2*i+3

theorem ordinary_order {s t : ℕ} (hst : s < t) (i : ℕ) :
    ordinaryLeft s t i < ordinaryRight s t i := by
  unfold ordinaryLeft ordinaryRight
  split_ifs <;> omega

theorem ordinary_range (s t i : ℕ) : i+2 < (ordinaryLeft s t i+4)/2 := by
  unfold ordinaryLeft
  split
  · omega
  · split <;> omega

theorem alternating_order {u v : ℕ} (huv : u < v) (i : ℕ) :
    alternatingLeft u v i < alternatingRight u v i := by
  unfold alternatingLeft alternatingRight
  split_ifs <;> omega

theorem alternating_range (u v i : ℕ) : i+2 < (alternatingLeft u v i+4)/2 := by
  unfold alternatingLeft
  split
  · omega
  · split <;> omega

abbrev TowerIndex := (ℕ × Fin 2) ⊕ (Fin 3 ⊕ ((ℕ × Fin 2) ⊕ ℕ))

def tag (s t u v : ℕ) : TowerIndex → Label × ℕ
  | .inl (i,z) => (.alternating (![alternatingLeft u v i,alternatingRight u v i] z+1),i+2)
  | .inr (.inl z) => (.alternating (![1,u+2,v+2] z),1)
  | .inr (.inr (.inl (i,z))) => (.ordinary (![ordinaryLeft s t i,ordinaryRight s t i] z),i+2)
  | .inr (.inr (.inr n)) => (.ordinary n,1)

def entry : Label × ℕ → LaurentSeries ℂ
  | (.ordinary s,j) => series (ordinaryCompanion (s+3) j)
  | (.alternating u,j) => series (alternatingCompanion (u+3) j)

theorem entry_eq (f : Label) (j : Fin f.width) :
    entry (f,j.val) = series (f.companion j) := by cases f <;> rfl

theorem tower_independent {s t u v : ℕ} (hst : s < t) (huv : u < v) :
    AlgebraicIndependent (field seeds) (fun i => entry (tag s t u v i)) := by
  have h := PrescribedMixed.independent 1 1 3 (u+4) (v+4)
    (ordinaryLeft s t) (ordinaryRight s t) (alternatingLeft u v) (alternatingRight u v)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by decide)
    (ordinary_order hst) (ordinary_range s t) (alternating_order huv) (alternating_range u v)
  convert h using 1
  funext z
  rcases z with ⟨i,z⟩|(z|(⟨i,z⟩|n))
  · fin_cases z <;> rfl
  · fin_cases z <;> rfl
  · exact (ordinary_tail_value 1 (ordinaryLeft s t) (ordinaryRight s t) i z).symm
  · exact (ordinary_base_value 1 (ordinaryLeft s t) (ordinaryRight s t) n).symm

/-- An indexed independent list of actual companions suffices whenever
it contains every positive row of the selected recurrence spaces. -/
theorem space_of_entries {ι κ : Type} {F : ι → Label} (A : κ → Label × ℕ)
    (ha : AlgebraicIndependent (field seeds) (fun k => entry (A k)))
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

/-- Any subfamily of these eight prescribed spaces. Parameters `s<t`
and `u<v` correspond to actual exponents `s+5,t+5` and `u+5,v+5`. -/
theorem space_of_eight {ι : Type} {F : ι → Label} {s t u v : ℕ}
    (hst : s < t) (huv : u < v) (hi : Function.Injective F)
    (hf : ∀ i, F i = .ordinary 0 ∨ F i = .ordinary 1 ∨
      F i = .ordinary (s+2) ∨ F i = .ordinary (t+2) ∨
      F i = .alternating 0 ∨ F i = .alternating 1 ∨
      F i = .alternating (u+2) ∨ F i = .alternating (v+2)) :
    SpaceIndependent F := by
  apply space_of_entries (tag s t u v) (tower_independent hst huv) hi
  intro i
  rcases hf i with h|h|h|h|h|h|h|h <;> rw [h] <;> intro j hj
  · have he : j.val=1 := by have := j.isLt; change j.val < 2 at this; omega
    exact ⟨.inr (.inr (.inr 0)),Prod.ext rfl he.symm⟩
  · have he : j.val=1 := by have := j.isLt; change j.val < 2 at this; omega
    exact ⟨.inr (.inr (.inr 1)),Prod.ext rfl he.symm⟩
  · by_cases he : j.val=1
    · exact ⟨.inr (.inr (.inr (s+2))),Prod.ext rfl he.symm⟩
    · have hj' : j.val < (s+6)/2 := j.isLt
      have hn : j.val-2+2=j.val := by omega
      have hP : ordinaryLeft s t (j.val-2)=s+2 := if_pos (by omega)
      refine ⟨.inr (.inr (.inl (j.val-2,0))),?_⟩
      change (Label.ordinary (ordinaryLeft s t (j.val-2)),j.val-2+2)=_
      rw [hP,hn]
  · by_cases he : j.val=1
    · exact ⟨.inr (.inr (.inr (t+2))),Prod.ext rfl he.symm⟩
    · have hj' : j.val < (t+6)/2 := j.isLt
      have hn : j.val-2+2=j.val := by omega
      by_cases hsmall : j.val-2+2 < (s+6)/2
      · have hQ : ordinaryRight s t (j.val-2)=t+2 := if_pos hsmall
        refine ⟨.inr (.inr (.inl (j.val-2,1))),?_⟩
        change (Label.ordinary (ordinaryRight s t (j.val-2)),j.val-2+2)=_
        rw [hQ,hn]
      · have hP : ordinaryLeft s t (j.val-2)=t+2 := by
          rw [ordinaryLeft,if_neg hsmall,if_pos (by omega)]
        refine ⟨.inr (.inr (.inl (j.val-2,0))),?_⟩
        change (Label.ordinary (ordinaryLeft s t (j.val-2)),j.val-2+2)=_
        rw [hP,hn]
  · have hj' : j.val < 1 := j.isLt
    omega
  · have he : j.val=1 := by have := j.isLt; change j.val < 2 at this; omega
    exact ⟨.inr (.inl 0),Prod.ext rfl he.symm⟩
  · by_cases he : j.val=1
    · exact ⟨.inr (.inl 1),Prod.ext rfl he.symm⟩
    · have hj' : j.val < (u+5)/2 := j.isLt
      have hn : j.val-2+2=j.val := by omega
      have hS : alternatingLeft u v (j.val-2)=u+1 := if_pos (by omega)
      refine ⟨.inl (j.val-2,0),?_⟩
      change (Label.alternating (alternatingLeft u v (j.val-2)+1),j.val-2+2)=_
      rw [hS,hn]
  · by_cases he : j.val=1
    · exact ⟨.inr (.inl 2),Prod.ext rfl he.symm⟩
    · have hj' : j.val < (v+5)/2 := j.isLt
      have hn : j.val-2+2=j.val := by omega
      by_cases hsmall : j.val-2+2 < (u+5)/2
      · have hT : alternatingRight u v (j.val-2)=v+1 := if_pos hsmall
        refine ⟨.inl (j.val-2,1),?_⟩
        change (Label.alternating (alternatingRight u v (j.val-2)+1),j.val-2+2)=_
        rw [hT,hn]
      · have hS : alternatingLeft u v (j.val-2)=v+1 := by
          rw [alternatingLeft,if_neg hsmall,if_pos (by omega)]
        refine ⟨.inl (j.val-2,0),?_⟩
        change (Label.alternating (alternatingLeft u v (j.val-2)+1),j.val-2+2)=_
        rw [hS,hn]

/-- The eight labels in a convenient fixed order. -/
def labels (s t u v : ℕ) : Fin 8 → Label :=
  ![.ordinary 0,.ordinary 1,.ordinary (s+2),.ordinary (t+2),
    .alternating 0,.alternating 1,.alternating (u+2),.alternating (v+2)]

theorem labels_independent {s t u v : ℕ} (hst : s < t) (huv : u < v) :
    SpaceIndependent (labels s t u v) := by
  have hi : Function.Injective (labels s t u v) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [labels]
  apply space_of_eight hst huv hi
  intro i
  fin_cases i <;> simp [labels]

/-- In particular, both signs at each exponent from three to six. -/
theorem three_through_six : SpaceIndependent (labels 0 1 0 1) :=
  labels_independent (by decide) (by decide)

/-- These eight spaces contribute exactly eighteen canonical generators. -/
theorem three_through_six_card :
    Fintype.card (Σ k : Fin 8, Fin (labels 0 1 0 1 k).width) = 18 := by decide

/-- Arbitrary rational bases and arbitrary rational representatives of
the eight independently chosen minimal recurrences. -/
theorem minimal_recurrences {s t u v : ℕ} (hst : s < t) (huv : u < v)
    (Q : ∀ k, Fin ((labels s t u v k).width+1) → RatFunc ℂ)
    (hl : ∀ k, Q k (Fin.last _) ≠ 0) (hf : ∀ k, Ann (Q k) (labels s t u v k).source)
    (B : ∀ k, Module.Basis (Fin (labels s t u v k).width) ℚ (rationalSolutions (Q k)))
    (U : ∀ k, Fin (labels s t u v k).width → ℕ → ℚ)
    (hU : ∀ k i, (U k i : SequenceGerm) = (B k i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ k, Fin (labels s t u v k).width => series (U i.1 i.2)) :=
  (labels_independent hst huv).minimal Q hl hf B U hU

end
end BinomialPowerSums.Coincident.MixedSpaces
