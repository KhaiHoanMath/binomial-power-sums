import BinomialPowerSums.CompanionBlocksRotatingTower

/-!
# Finite prefixes without a supply of future exponents

Introduce auxiliary velocities for the finitely many pair entries
outside the given family. They are used only as invariants. A pair at
a level with no new rows has no restriction at all. A pair at a level
with new rows need only avoid the individual exponents already used
or scheduled for that level.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Rotating

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Level n means companion index n+1. Only levels at which some
individual row is scheduled impose an avoidance condition. -/
def Compatible {ι : Type*} (P Q : ℕ → ℕ) (r j : ι → ℕ) : Prop :=
  ∀ n,(∃ i,j i=n+1) → ∀ i,j i ≤ n+1 → r i ≠ P n ∧ r i ≠ Q n

theorem compatible_stages {ι κ : Type*} [Finite ι] [Finite κ]
    (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hj : ∀ i,0 < j i)
    (hc : Compatible P Q r j)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) (k : ℕ) :
    AlgebraicIndependent (field seeds) (fun z => rationalLift (family P Q r j v k z)) := by
  classical
  let S := (Finset.range k).image P ∪ (Finset.range k).image Q
  let T := S.filter fun x => 3 ≤ x ∧ x ≠ P 0 ∧ x ≠ Q 0 ∧ x ∉ Set.range r
  have hT (x : T) : 3 ≤ x.val ∧ x.val ≠ P 0 ∧ x.val ≠ Q 0 ∧ x.val ∉ Set.range r :=
    (Finset.mem_filter.mp x.property).2
  let R : ι ⊕ T → ℕ := Sum.elim r Subtype.val
  let J : ι ⊕ T → ℕ := Sum.elim j (fun _ => k+1)
  have hR (i) : 3 ≤ R i := by
    rcases i with i | x
    · exact hr i
    · exact (hT x).1
  have hinjR : Function.Injective R := by
    rintro (i|x) (l|y) h
    · exact congrArg Sum.inl (hinj h)
    · exact ((hT y).2.2.2 ⟨i,h⟩).elim
    · exact ((hT x).2.2.2 ⟨l,h.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have hneR (i) : R i ≠ P 0 ∧ R i ≠ Q 0 := by
    rcases i with i | x
    · exact hne i
    · exact ⟨(hT x).2.1,(hT x).2.2.1⟩
  have hJ (i) : 0 < J i := by
    rcases i with i | x
    · exact hj i
    · exact Nat.succ_pos _
  have hready : Ready P Q R J k := by
    intro n hn h
    have hrow : ∃ i,j i=n+1 := by
      rcases h with ⟨i|x,hi⟩
      · exact ⟨i,hi⟩
      · change k+1=n+1 at hi
        omega
    have hs (a : ℕ) (ha : 3 ≤ a) (ham : a ∈ S)
        (hax : ∀ i,j i ≤ n+1 → r i ≠ a) : Source P Q R J n a := by
      by_cases h₁ : a=P 0
      · exact .inl h₁
      by_cases h₂ : a=Q 0
      · exact .inr (.inl h₂)
      refine Or.inr (Or.inr ?_)
      by_cases h₃ : a ∈ Set.range r
      · obtain ⟨i,hi⟩ := h₃
        exact ⟨Sum.inl i,hi,lt_of_not_ge (fun h => hax i h hi)⟩
      · have hm : a ∈ T := Finset.mem_filter.mpr ⟨ham,ha,h₁,h₂,h₃⟩
        exact ⟨Sum.inr ⟨a,hm⟩,rfl,Nat.succ_lt_succ hn⟩
    have hm := Finset.mem_range.mpr hn
    exact ⟨hs _ (hP n) (Finset.mem_union_left _ (Finset.mem_image_of_mem P hm))
        (fun i hi => (hc n hrow i hi).1),
      hs _ ((hP n).trans (hPQ n).le) (Finset.mem_union_right _ (Finset.mem_image_of_mem Q hm))
        (fun i hi => (hc n hrow i hi).2)⟩
  have h := stages P Q hP hPQ R J hR hinjR hneR hJ v hv hz hlin k hready
  let f : Index ι κ k → Index (ι ⊕ T) κ k :=
    Option.map (Sum.map (Sum.map Sum.inl id) id)
  have hf : Function.Injective f := by
    exact Option.map_injective (Sum.map_injective.mpr
      ⟨Sum.map_injective.mpr ⟨Sum.inl_injective,Function.injective_id⟩,Function.injective_id⟩)
  convert h.comp f hf using 1
  funext z
  rcases z with _ | ((i|u)|x) <;> rfl

end
end BinomialPowerSums.Coincident.CompanionBlocks.Rotating
