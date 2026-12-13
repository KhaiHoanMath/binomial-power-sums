import BinomialPowerSums.CoincidentOrdinaryTriple
import BinomialPowerSums.MixedPairs

/-!
# Four coincident first companions together with every seed

Three ordinary exponents may now be used at the first positive index.
The alternating first row and both two-row tails attach over the same
earlier-stage fields as before.
-/

namespace BinomialPowerSums.Coincident.MixedTriple
open CompanionJets PrimeJet PrimeJet.SharedPrime Companions
open scoped LaurentSeries RatFunc
noncomputable section

abbrev K := RatFunc ℂ
abbrev L := LaurentSeries ℂ

def ordinaryRows (s t u : ℕ) : Fin 3 → L :=
  ![series (ordinaryCompanion (s+3) 1), series (ordinaryCompanion (t+3) 1),
    series (ordinaryCompanion (u+3) 1)]

def initial (s t u : ℕ) : Fin 3 ⊕ Label → L :=
  Sum.elim (ordinaryRows s t u) (fun f ↦ series (f.companion f.seedIndex))

theorem initial_independent {s t u : ℕ} (hst : s < t) (htu : t < u) :
    AlgebraicIndependent K (initial s t u) := by
  have ht : AlgebraicIndependent (field seeds) (ordinaryRows s t u) :=
    OrdinaryBlocks.ordinary_triple (s := s+2) (t := t+2) (u := u+2)
      (by omega) (by omega) (by omega)
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _ ht
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

private theorem ordinary_mem (s : ℕ) :
    series (ordinaryCompanion (s+3) 1) ∈ MixedPairs.below 1 := by
  let k : Fin (Label.ordinary s).width := ⟨1, by simp only [Label.width]; omega⟩
  exact .inr ⟨_, k, _, companion_row _ _,
    Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : 1 < 2)), 0, rfl⟩

theorem initial_lower (s t u : ℕ) (i : Fin 3 ⊕ Label) :
    initial s t u i ∈ seeds ∪ lower 2 := by
  cases i with
  | inl i =>
    fin_cases i
    · exact .inr ⟨s+2,1,0,by decide,rfl⟩
    · exact .inr ⟨t+2,1,0,by decide,rfl⟩
    · exact .inr ⟨u+2,1,0,by decide,rfl⟩
  | inr f => exact .inl ⟨f,f.seedIndex,rfl,0,rfl⟩

theorem initial_below (s t u : ℕ) (i : Fin 3 ⊕ Label) :
    initial s t u i ∈ MixedPairs.below 1 := by
  cases i with
  | inl i =>
    fin_cases i
    · exact ordinary_mem s
    · exact ordinary_mem t
    · exact ordinary_mem u
  | inr f => exact .inl ⟨f,f.seedIndex,rfl,0,rfl⟩

/-- All seeds, three ordinary and one alternating first companion, and
two companions of each family at every higher index, jointly over `ℂ(z)`. -/
theorem with_all_seeds {s t u : ℕ} (hst : s < t) (htu : t < u)
    (a : ℕ) (P Q S T : ℕ → ℕ) (hpq : ∀ i, P i < Q i)
    (hu : ∀ i, i+2 < (P i+4)/2) (hST : ∀ i, S i < T i)
    (hw : ∀ i, i+2 < (S i+4)/2) :
    AlgebraicIndependent K
      (MixedPairs.combined (initial s t u) 1 a P Q S T) := by
  apply MixedPairs.combine 1 a P Q S T hpq (by simpa [Nat.add_assoc] using hu) hST hw
    (initial_independent hst htu) (initial_lower s t u) (initial_below s t u)

end
end BinomialPowerSums.Coincident.MixedTriple
