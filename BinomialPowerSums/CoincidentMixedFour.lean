import BinomialPowerSums.CoincidentOrdinaryFour
import BinomialPowerSums.MixedPairs

/-! # Five coincident first companions together with every seed

The four ordinary exponents three through six coexist with one alternating
first companion, all seeds of both families, and the previously established
two-ordinary/two-alternating tails at every later positive index.
-/
namespace BinomialPowerSums.Coincident.MixedFour
open CompanionJets PrimeJet PrimeJet.SharedPrime Companions
open scoped LaurentSeries RatFunc
noncomputable section

abbrev K := RatFunc ℂ
abbrev L := LaurentSeries ℂ

def ordinaryRows (i : Fin 4) : L := series (ordinaryCompanion (i.val+3) 1)

def initial : Fin 4 ⊕ Label → L :=
  Sum.elim ordinaryRows (fun f ↦ series (f.companion f.seedIndex))

theorem initial_independent : AlgebraicIndependent K initial := by
  have ht : AlgebraicIndependent (field seeds) ordinaryRows := by
    convert HarmonicDigits.ordinary_three_four_five_six using 1
    funext i
    fin_cases i <;> rfl
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _ ht
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

theorem initial_lower (i : Fin 4 ⊕ Label) : initial i ∈ seeds ∪ lower 2 := by
  cases i with
  | inl i => exact .inr ⟨i.val+2,1,0,by decide,rfl⟩
  | inr f => exact .inl ⟨f,f.seedIndex,rfl,0,rfl⟩

theorem initial_below (i : Fin 4 ⊕ Label) : initial i ∈ MixedPairs.below 1 := by
  cases i with
  | inl i =>
    let k : Fin (Label.ordinary i.val).width := ⟨1,by simp only [Label.width]; omega⟩
    exact .inr ⟨_,k,_,companion_row _ _,
      Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : 1 < 2)),0,rfl⟩
  | inr f => exact .inl ⟨f,f.seedIndex,rfl,0,rfl⟩

/-- Four ordinary and one alternating first companion, all seeds, and
four companions at every later positive index are jointly independent. -/
theorem with_all_seeds (a : ℕ) (P Q S T : ℕ → ℕ) (hpq : ∀ i, P i < Q i)
    (hu : ∀ i, i+2 < (P i+4)/2) (hST : ∀ i, S i < T i)
    (hw : ∀ i, i+2 < (S i+4)/2) :
    AlgebraicIndependent K (MixedPairs.combined initial 1 a P Q S T) := by
  apply MixedPairs.combine 1 a P Q S T hpq (by simpa [Nat.add_assoc] using hu) hST hw
    initial_independent initial_lower initial_below

end
end BinomialPowerSums.Coincident.MixedFour
