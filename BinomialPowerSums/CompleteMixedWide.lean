import BinomialPowerSums.CompleteMixedPairCriterion
import BinomialPowerSums.CompleteMixedMatrix
import BinomialPowerSums.CompleteMixedSpaces

/-!
# Two repeated ordinary positions at eight exponents

The same arbitrary higher index can be used in addition to index one
throughout exponents five to twelve. Specializing it to two lets us
adjoin two entire ordinary tails. The lowest two alternating indices
and arbitrary later pairs remain available as well.
-/

namespace BinomialPowerSums.CompleteMixed

open Coincident DigitTangent HarmonicDigits PrimeJet SharedPrime CompanionJets
  Companions Samples MixedSpaces LucasRelations
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

local notation "E" => field seeds

theorem powers_min (i) : 5 ≤ powers i := by cases i <;> simp [powers]
theorem powers_injective : Function.Injective powers := by
  change ∀ i j, powers i = powers j → i = j
  decide

/-- All sixteen rows with the same two indices, including higher
deformation indices beyond the recurrence range. -/
theorem sixteen (j : ℕ) (hj : 2 ≤ j) : AlgebraicIndependent E (ordinaryPair powers j) :=
  ordinary_pair_criterion powers (fun i ↦ (by decide : 3 ≤ 5).trans (powers_min i))
    powers_injective Samples.independent j hj

abbrev Later := (ℕ × Fin 2) ⊕ Samples.Row

def choice (a b : ℕ) (i : Fin 2) := ![a,b] i

def laterPowers (a b : ℕ) : Later → ℕ :=
  Sum.elim (fun z ↦ choice a b z.2) (fun z ↦ powers z.1)

def laterOrders : Later → ℕ :=
  Sum.elim (fun z ↦ z.1+3) (fun z ↦ if z.2 then 2 else 1)

private theorem higher (a b : ℕ) (ha : 5 ≤ a) (hab : a < b) :
    AlgebraicIndependent E (fun z ↦ series
      (ordinaryCompanion (laterPowers a b z) (laterOrders z))) := by
  have hle : E ≤ field (seeds ∪ SharedPrime.lower 3) :=
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  let K := IntermediateField.extendScalars hle
  have hh := Triples.higher_pairs (fun _ : ℕ ↦ a) (fun _ ↦ b) (fun i ↦ i+3)
    (fun _ ↦ by omega) (fun _ ↦ hab) (fun _ ↦ by omega) (fun _ _ h ↦ Nat.add_right_cancel h)
  have h := (sixteen 2 (by decide)).sumElim_of_tower (S:=K) (by
    rintro _ ⟨z,rfl⟩
    have hi : ordinaryPair powers 2 z ∈ field (seeds ∪ SharedPrime.lower 3) := by
      apply IntermediateField.subset_adjoin
      refine .inr ⟨powers z.1-1,if z.2 then 2 else 1,0,by split <;> decide,?_⟩
      rw [Nat.sub_add_cancel (by have := powers_min z.1; omega : 1 ≤ powers z.1)]
      rfl
    exact ⟨⟨_,hi⟩,rfl⟩) hh
  convert h using 1
  funext z
  cases z <;> rfl

abbrev Full := Fin 2 ⊕ Later

def fullPowers (a b : ℕ) : Full → ℕ := Sum.elim (fun i ↦ i.val+3) (laterPowers a b)
def fullOrders : Full → ℕ := Sum.elim (fun _ ↦ 1) laterOrders

private theorem later_min (a b : ℕ) (ha : 5 ≤ a) (hab : a < b) (z) :
    5 ≤ laterPowers a b z := by
  rcases z with ⟨n,i⟩|i
  · fin_cases i <;> simp [laterPowers,choice] <;> omega
  · exact powers_min i.1

theorem ordinary_full (a b : ℕ) (ha : 5 ≤ a) (hab : a < b) :
    AlgebraicIndependent E (fun z ↦ series
      (ordinaryCompanion (fullPowers a b z) (fullOrders z))) := by
  let r (i : Fin 2) : Exponent := ⟨i.val+3,by omega⟩
  let e (z : Later) : Exponent :=
    ⟨laterPowers a b z,(by decide : 3 ≤ 5).trans (later_min a b ha hab z)⟩
  have h := append_rows r (fun _ ↦ 1) e laterOrders
    (fun _ _ h ↦ Fin.ext (Nat.add_right_cancel (congrArg (fun t : Exponent ↦ t.val) h)))
    (fun _ ↦ by decide)
    (fun i z h ↦ by
      have hh : i.val+3 = laterPowers a b z := congrArg (fun t : Exponent ↦ t.val) h
      have := later_min a b ha hab z
      omega) (higher a b ha hab)
  convert h using 1
  funext z
  cases z <;> rfl

abbrev Wide := (ℕ × Fin 2) ⊕ (Full ⊕ Low)

def wideTag (a b u v : ℕ) : Wide → Label × ℕ
  | .inl (n,k) => (.alternating (![left u v n,right u v n] k + 1),n+3)
  | .inr (.inl z) => (.ordinary (fullPowers a b z - 3),fullOrders z)
  | .inr (.inr z) => (.alternating z.val.1,z.val.2)

theorem wide_independent (a b u v : ℕ) (ha : 5 ≤ a) (hab : a < b) (huv : u < v) :
    AlgebraicIndependent E (fun z ↦ entry (wideTag a b u v z)) := by
  have hr (z : Full) : 3 ≤ fullPowers a b z := by
    rcases z with i|z
    · exact Nat.le_add_left _ _
    · exact (by decide : 3 ≤ 5).trans (later_min a b ha hab z)
  have h := all_low (fullPowers a b) fullOrders hr
    (by rintro (i | (⟨n,k⟩|⟨l,k⟩)) <;> simp [fullOrders,laterOrders]; split <;> decide)
    (ordinary_full a b ha hab) (left u v) (right u v) (fun n ↦ n+3)
    (fun n ↦ alternating_order huv (n+1)) (fun n ↦ by omega)
    (fun _ _ h ↦ Nat.add_right_cancel h) (fun n ↦ alternating_range u v (n+1))
  convert h using 1
  funext z
  rcases z with ⟨n,k⟩ | (i|i)
  · rfl
  · simp [wideTag,entry,entries,Nat.sub_add_cancel (hr i)]
  · rfl

end
end BinomialPowerSums.CompleteMixed
