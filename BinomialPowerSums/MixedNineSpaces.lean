import BinomialPowerSums.MixedTowerVariableTails
import BinomialPowerSums.PrescribedMixedSpaces

/-! # Nine complete prescribed ordinary and alternating solution spaces

The ordinary cubic and quartic, two distinct ordinary exponents at least
five, the alternating exponents three, four and five, and two distinct
alternating exponents at least six have jointly independent complete
rational solution bases. All intermediate canonical companions in these
nine spaces are included, and arbitrary rational representatives are allowed.
-/

namespace BinomialPowerSums.Coincident.MixedNineSpaces

open CompanionJets Companions PrimeJet LucasRelations AperySpace FactorCriterion
open PrescribedMixed MixedSpaces
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

private theorem independent_of_value_eq {K A ι : Type*}
    [CommRing K] [CommRing A] [Algebra K A]
    {x y : ι → A} (h : AlgebraicIndependent K x) (hxy : ∀ i,x i=y i) :
    AlgebraicIndependent K y := by
  have he : x=y := funext hxy
  rw [← he]
  exact h

abbrev TowerIndex := (ℕ × Fin 2) ⊕ (Fin 4 ⊕ OrdinaryIndex)

/-- The first signed stage has room for the two fixed small exponents
and the two prescribed higher exponents. -/
def tag (s t u v : ℕ) : TowerIndex → Label × ℕ
  | .inl (i,z) => (.alternating
      (![alternatingLeft (u+1) (v+1) i,alternatingRight (u+1) (v+1) i] z+1),i+2)
  | .inr (.inl z) => (.alternating (![1,2,u+3,v+3] z),1)
  | .inr (.inr (.inl (i,z))) => (.ordinary (![ordinaryLeft s t i,ordinaryRight s t i] z),i+2)
  | .inr (.inr (.inr n)) => (.ordinary n,1)

theorem tower_independent {s t u v : ℕ} (hst : s < t) (huv : u < v) :
    AlgebraicIndependent (field seeds) (fun i ↦ entry (tag s t u v i)) := by
  have he : Function.Injective (![4,5,u+6,v+6] : Fin 4 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hj : ∀ i : Fin 4,1 < (![4,5,u+6,v+6] i)/2 := by
    intro i
    fin_cases i <;> dsimp <;> omega
  have h := MixedTowerVariable.with_signed_tail (n:=4) (by decide)
    1 (by decide) (ordinaryLeft s t) (ordinaryRight s t)
    (ordinary_order hst) (ordinary_range s t)
    ![4,5,u+6,v+6] (fun _ ↦ 1) he (fun _ ↦ by decide) hj
    1 (by decide) (fun _ ↦ le_rfl)
    (alternatingLeft (u+1) (v+1)) (alternatingRight (u+1) (v+1))
    (alternating_order (by omega)) (alternating_range (u+1) (v+1))
  apply independent_of_value_eq h
  intro z
  rcases z with ⟨i,z⟩|(z|(⟨i,z⟩|n))
  · fin_cases z <;> rfl
  · fin_cases z <;> rfl
  · exact ordinary_tail_value 1 (ordinaryLeft s t) (ordinaryRight s t) i z
  · exact ordinary_base_value 1 (ordinaryLeft s t) (ordinaryRight s t) n

/-- Any distinct subfamily of the nine complete prescribed spaces.
The higher actual exponents are `s+5,t+5` and `u+6,v+6`. -/
theorem space_of_nine {ι : Type} {F : ι → Label} {s t u v : ℕ}
    (hst : s < t) (huv : u < v) (hi : Function.Injective F)
    (hf : ∀ i,F i = .ordinary 0 ∨ F i = .ordinary 1 ∨
      F i = .ordinary (s+2) ∨ F i = .ordinary (t+2) ∨
      F i = .alternating 0 ∨ F i = .alternating 1 ∨ F i = .alternating 2 ∨
      F i = .alternating (u+3) ∨ F i = .alternating (v+3)) :
    SpaceIndependent F := by
  apply space_of_entries (tag s t u v) (tower_independent hst huv) hi
  intro i
  rcases hf i with h|h|h|h|h|h|h|h|h <;> rw [h] <;> intro j hj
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
  · have he : j.val=1 := by have := j.isLt; change j.val < 2 at this; omega
    exact ⟨.inr (.inl 1),Prod.ext rfl he.symm⟩
  · by_cases he : j.val=1
    · exact ⟨.inr (.inl 2),Prod.ext rfl he.symm⟩
    · have hj' : j.val < (u+6)/2 := j.isLt
      have hn : j.val-2+2=j.val := by omega
      have hP : alternatingLeft (u+1) (v+1) (j.val-2)=u+2 := by
        rw [alternatingLeft,if_pos (by omega)]
      refine ⟨.inl (j.val-2,0),?_⟩
      change (Label.alternating (alternatingLeft (u+1) (v+1) (j.val-2)+1),j.val-2+2)=_
      rw [hP,hn]
  · by_cases he : j.val=1
    · exact ⟨.inr (.inl 3),Prod.ext rfl he.symm⟩
    · have hj' : j.val < (v+6)/2 := j.isLt
      have hn : j.val-2+2=j.val := by omega
      by_cases hsmall : j.val-2+2 < (u+1+5)/2
      · have hQ : alternatingRight (u+1) (v+1) (j.val-2)=v+2 := by
          rw [alternatingRight,if_pos hsmall]
        refine ⟨.inl (j.val-2,1),?_⟩
        change (Label.alternating (alternatingRight (u+1) (v+1) (j.val-2)+1),j.val-2+2)=_
        rw [hQ,hn]
      · have hS : alternatingLeft (u+1) (v+1) (j.val-2)=v+2 := by
          rw [alternatingLeft,if_neg hsmall,if_pos (by omega)]
        refine ⟨.inl (j.val-2,0),?_⟩
        change (Label.alternating (alternatingLeft (u+1) (v+1) (j.val-2)+1),j.val-2+2)=_
        rw [hS,hn]

/-- The nine labels in a fixed order. -/
def labels (s t u v : ℕ) : Fin 9 → Label :=
  ![.ordinary 0,.ordinary 1,.ordinary (s+2),.ordinary (t+2),
    .alternating 0,.alternating 1,.alternating 2,.alternating (u+3),.alternating (v+3)]

theorem labels_independent {s t u v : ℕ} (hst : s < t) (huv : u < v) :
    SpaceIndependent (labels s t u v) := by
  have hi : Function.Injective (labels s t u v) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [labels]
  apply space_of_nine hst huv hi
  intro i
  fin_cases i <;> simp [labels]

/-- Both signs from exponent three through six, together with the entire
alternating exponent-seven solution space. -/
theorem through_six_and_signed_seven : SpaceIndependent (labels 0 1 0 1) :=
  labels_independent (by decide) (by decide)

/-- The explicit nine-space case contributes twenty-one canonical generators. -/
theorem through_six_and_signed_seven_card :
    Fintype.card (Σ k : Fin 9, Fin (labels 0 1 0 1 k).width)=21 := by decide

/-- Arbitrary rational solution bases and arbitrary representatives of
the nine prescribed minimal recurrences are jointly independent. -/
theorem minimal_recurrences {s t u v : ℕ} (hst : s < t) (huv : u < v)
    (Q : ∀ k,Fin ((labels s t u v k).width+1) → RatFunc ℂ)
    (hl : ∀ k,Q k (Fin.last _) ≠ 0) (hf : ∀ k,Ann (Q k) (labels s t u v k).source)
    (B : ∀ k,Module.Basis (Fin (labels s t u v k).width) ℚ (rationalSolutions (Q k)))
    (U : ∀ k,Fin (labels s t u v k).width → ℕ → ℚ)
    (hU : ∀ k i,(U k i : SequenceGerm)=(B k i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ k,Fin (labels s t u v k).width ↦ series (U i.1 i.2)) :=
  (labels_independent hst huv).minimal Q hl hf B U hU

end
end BinomialPowerSums.Coincident.MixedNineSpaces
