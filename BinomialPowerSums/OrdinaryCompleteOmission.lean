import BinomialPowerSums.OrdinaryCompleteExchange

/-!
# Simultaneous ordinary and signed collections with at most one omission

Retain every row of the two larger ordinary exponents together with
indices one and two of a third, and the complete cubic and quartic.
From one prescribed positive index at each of arbitrarily many
distinct alternating exponents, all but at most one are retained.
For first signed rows, the omission can be made before adjoining both
signed rows at every higher index.
-/

namespace BinomialPowerSums.Coincident.DigitTangent.Triples

open PrimeJet SharedPrime HarmonicDigits CompanionJets Companions CompanionBlocks.Rotating
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "L" => LaurentSeries ℂ
local notation "K" => field seeds

def fixedRows (s : Fin 3 → ℕ) (z : FamilyIndex) : L :=
  series (ordinaryCompanion ((ordinaryTag s z).1+3) (ordinaryTag s z).2)

def singles (s : Fin 3 → ℕ) : Fin 3 → ℕ := ![3,4,s 0+3]

def retained (s : Fin 3 → ℕ) :=
  ordinaryFamily (fun _ ↦ s 1+3) (fun _ ↦ s 2+3) (singles s) (fun _ ↦ 1)

def extra : FamilyIndex := .inr (.inr (0,1))

theorem retained_range (s : Fin 3 → ℕ) (z : FamilyIndex) (hz : z ≠ extra) :
    fixedRows s z ∈ Set.range (retained s) := by
  rcases z with i | (⟨n,k⟩|⟨l,k⟩)
  · fin_cases i
    · exact ⟨.inr 0,rfl⟩
    · exact ⟨.inr 1,rfl⟩
  · fin_cases k
    · exact ⟨.inl (n+2,true),rfl⟩
    · exact ⟨.inl (n+2,false),rfl⟩
  · fin_cases l
    · fin_cases k
      · exact ⟨.inr 2,rfl⟩
      · exact (hz rfl).elim
    · exact ⟨.inl (k.val,true),rfl⟩
    · exact ⟨.inl (k.val,false),rfl⟩

variable {ι : Type*} [Nonempty ι]

theorem singles_data (s : Fin 3 → ℕ) (hs : 2 ≤ s 0) (hm : StrictMono s) :
    (∀ i, 3 ≤ singles s i) ∧ Function.Injective (singles s) ∧
      ∀ i, singles s i ≠ s 1+3 ∧ singles s i ≠ s 2+3 := by
  have ha := hm (by decide : (0:Fin 3) < 1)
  have hb := hm (by decide : (1:Fin 3) < 2)
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [singles]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [singles] at h ⊢ <;> omega
  · intro i
    fin_cases i <;> simp [singles] <;> omega

set_option maxHeartbeats 800000 in
/-- The index to be omitted, if any, may depend on the whole prescribed
family. There is only one omission even for an infinite family. -/
theorem signed_except_one (s : Fin 3 → ℕ) (hs : 2 ≤ s 0) (hm : StrictMono s)
    (e j : ι → ℕ) (he : Function.Injective e) (hj : ∀ i, 0 < j i)
    (hw : ∀ i, j i < e i/2) :
    ∃ k : ι, AlgebraicIndependent K
      (Sum.elim (fun i : {l // l ≠ k} ↦ series (alternatingCompanion (e i.val) (j i.val)))
        (fixedRows s)) := by
  obtain ⟨hr,hi,hn⟩ := singles_data s hs hm
  have h := SignedFreedom.mixed (fun _ ↦ s 1+3) (fun _ ↦ s 2+3)
    (fun _ ↦ by omega) (fun _ ↦ Nat.add_lt_add_right (hm (by decide : (1:Fin 3) < 2)) 3)
    (singles s) (fun _ ↦ 1) hr hi hn (fun _ ↦ by decide) (fun _ _ i _ ↦ hn i) e j he hj hw
  exact exchange_one (x:=fixedRows s) (v:=retained s)
    (y:=fun i ↦ series (alternatingCompanion (e i) (j i)))
    (ordinary_tag_independent s hs hm) h extra (retained_range s)

theorem fixedRows_mem (s : Fin 3 → ℕ) (z : FamilyIndex) :
    fixedRows s z ∈ CompanionBlocks.SignedPairs.base 2 := by
  refine .inr ⟨(ordinaryTag s z).1+2,(ordinaryTag s z).2,?_⟩
  rw [U,rationalLift_apply,lift_mk]
  rfl

variable {κ : Type}

/-- After the one omission at index one, no other index loses any
of the two arbitrary rows. A label omitted at index one is still
available at every higher admissible level. -/
theorem signed_pairs_except_one (s : Fin 3 → ℕ) (hs : 2 ≤ s 0) (hm : StrictMono s)
    (e : ι → ℕ) (he : Function.Injective e) (hmin : ∀ i, 4 ≤ e i)
    (S T D : κ → ℕ) (hst : ∀ i, S i < T i)
    (hd : ∀ i, 2 ≤ D i) (hdi : Function.Injective D) (hw : ∀ i, D i < (S i+4)/2) :
    ∃ k : ι, AlgebraicIndependent K
      (Sum.elim (HalfBlocks.towerRows S T D)
        (Sum.elim (fun i : {l // l ≠ k} ↦ series (alternatingCompanion (e i.val) 1))
          (fixedRows s))) := by
  obtain ⟨k,h⟩ := signed_except_one s hs hm e (fun _ ↦ 1) he
    (fun _ ↦ by decide) (fun i ↦ by have := hmin i; omega)
  have hle : K ≤ field (CompanionBlocks.SignedPairs.base 2) :=
    IntermediateField.adjoin.mono _ _ _ (fun _ h ↦ .inl (.inl h))
  let E := IntermediateField.extendScalars hle
  have htail : AlgebraicIndependent E (HalfBlocks.towerRows S T D) :=
    CompanionBlocks.SignedPairs.tower 1 (by decide) S T D hst hd hdi hw
  refine ⟨k,h.sumElim_of_tower (S:=E) ?_ htail⟩
  rintro _ ⟨(i|z),rfl⟩
  · have hmin' := hmin i.val
    have hh : series (alternatingCompanion (e i.val) 1) ∈
        field (CompanionBlocks.SignedPairs.base 2) :=
      IntermediateField.subset_adjoin _ _ (CompanionBlocks.SignedPairs.signed_mem
        (by omega) (by omega) (by decide))
    exact ⟨⟨_,hh⟩,rfl⟩
  · have hh : fixedRows s z ∈ field (CompanionBlocks.SignedPairs.base 2) :=
      IntermediateField.subset_adjoin _ _ (fixedRows_mem s z)
    exact ⟨⟨_,hh⟩,rfl⟩

end
end BinomialPowerSums.Coincident.DigitTangent.Triples
