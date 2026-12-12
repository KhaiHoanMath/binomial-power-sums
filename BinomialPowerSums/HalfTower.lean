import BinomialPowerSums.HalfSlope
import BinomialPowerSums.HalfPairField
import BinomialPowerSums.HalfPairPeak
import BinomialPowerSums.HalfStages
import BinomialPowerSums.LucasFamilyAlternating

/-! # Two alternating exponents at each positive index

The first pair is independent over all seed derivatives. Each later
pair is independent over the field containing the derivatives of all
lower rows. The exponents may vary from one index to the next.
For two fixed exponents this permits both complete solution spaces
and the one-dimensional space of the alternating cubic.
-/

namespace BinomialPowerSums.HalfBlocks

open PrimeJet CompanionJets Companions LucasRelations AperySpace FactorCriterion
open scoped LaurentSeries RatFunc
noncomputable section

variable {ι : Type}

private theorem previous_mem {s i j : ℕ} (hi : i < (s+4)/2) (hij : i < j) :
    series (alternatingCompanion (s+4) i) ∈ field (seeds ∪ earlier (.alternating 0) j) := by
  let k : Fin (Label.alternating (s+1)).width := ⟨i,hi⟩
  apply IntermediateField.subset_adjoin
  refine .inr ⟨_,k,_,companion_row _ _,?_,0,rfl⟩
  exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,hij⟩)

/-- At each stage `J i`, take one row at each of exponents `S i + 4`
and `T i + 4`. -/
def towerRows (S T J : ι → ℕ) (z : ι × Fin 2) :=
  series (alternatingCompanion (![S z.1,T z.1] z.2 + 4) (J z.1))

theorem has_slope (s j : ℕ) (hs : 2 ≤ s) (hj : 0 < j) : Slope s j := by
  unfold Slope
  simp only [row,PowerSeries.coeff_mk,signAt,leading,amp,← mul_assoc]
  simpa only [← mul_assoc] using slope s j hs hj

/-- The two exponents may be chosen anew at every index above one. -/
theorem higher_pair {s t j : ℕ} (hs : 3 ≤ s) (hst : s < t) (hj : 2 ≤ j) (hw : j < (s+1)/2) :
    AlgebraicIndependent (field (seeds ∪ earlier (.alternating 0) j))
      ![series (alternatingCompanion (s+1) j),series (alternatingCompanion (t+1) j)] :=
  higher_pair_of_cross hs hst hj hw
    (cross_jump hs hst hj hw (has_slope _ _ (by omega) (by omega))
      (has_slope _ _ (by omega) (by omega))) (cross_supported hs hst hj hw)

/-- Simultaneous adjunction of pairs at arbitrarily many distinct
positive indices. The exponent pair is chosen independently at each index. -/
theorem alternating_tower (S T J : ι → ℕ) (hst : ∀ i, S i < T i)
    (hpos : ∀ i, 0 < J i) (hw : ∀ i, J i < (S i+4)/2) (hj : Function.Injective J) :
    AlgebraicIndependent (field seeds) (towerRows S T J) := by
  let B (i : ι) := if J i = 1 then seeds else seeds ∪ earlier (.alternating 0) (J i)
  refine independent_by_rank (κ := Fin 2) J hj (fun i k ↦ towerRows S T J (i,k))
    (field seeds) (fun i ↦ field (B i)) ?_ ?_ ?_
  · intro i
    apply IntermediateField.adjoin.mono
    unfold B
    split
    · exact Set.Subset.refl _
    · exact Set.subset_union_left
  · intro i
    have hs : 3 ≤ S i + 3 := by omega
    have ht : S i + 3 < T i + 3 := Nat.add_lt_add_right (hst i) 3
    have he : (fun k ↦ towerRows S T J (i,k)) =
        ![series (alternatingCompanion (S i+4) (J i)),
          series (alternatingCompanion (T i+4) (J i))] := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    by_cases h : J i = 1
    · rw [show B i = seeds from if_pos h,h]
      exact alternating_pair hs ht
    · rw [show B i = seeds ∪ earlier (.alternating 0) (J i) from if_neg h]
      exact higher_pair hs ht (by have := hpos i; omega) (hw i)
  · intro i b hb k
    have hb' : J i ≠ 1 := by have := hpos b; omega
    rw [show B i = seeds ∪ earlier (.alternating 0) (J i) from if_neg hb']
    fin_cases k
    · exact previous_mem (hw b) hb
    · have h₁ := hw b
      have h₂ := hst b
      exact previous_mem (s := T b) (i := J b) (by omega) hb

/-- The same tower over the rational functions, together with every
ordinary and alternating seed in every exponent at least three. -/
theorem seeds_and_alternating_tower (S T J : ι → ℕ) (hst : ∀ i, S i < T i)
    (hpos : ∀ i, 0 < J i) (hw : ∀ i, J i < (S i+4)/2) (hj : Function.Injective J) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (towerRows S T J) (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply seeds_independent.sumElim_of_tower (S := field seeds) _
    (alternating_tower S T J hst hpos hw hj)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

/-- Any subfamily of the two prescribed noncubic alternating spaces and
the cubic. Above the width of the shorter recurrence, fill the spare slot
with a larger exponent, then restrict the independent family. -/
theorem alternating_spaces_of_pairs {s t : ℕ} (hst : s < t) {F : ι → Label}
    (hi : Function.Injective F)
    (hf : ∀ i, F i = .alternating (s+1) ∨ F i = .alternating (t+1) ∨
      F i = .alternating 0) : SpaceIndependent F := by
  let I := {j : ℕ // 0 < j ∧ j < (t+4)/2}
  let S (j : I) := if j.val < (s+4)/2 then s else t
  let T (j : I) := if j.val < (s+4)/2 then t else t+1
  let J (j : I) := j.val
  have hst' (j : I) : S j < T j := by
    unfold S T
    split
    · exact hst
    · exact Nat.lt_succ_self _
  have hw (j : I) : J j < (S j+4)/2 := by
    unfold J S
    split
    · assumption
    · exact j.property.2
  have ht := alternating_tower S T J hst' (fun i ↦ i.property.1) hw
    (fun _ _ h ↦ Subtype.ext h)
  let D (z : I × Fin 2) : Label × ℕ := (.alternating (![S z.1,T z.1] z.2 + 1),J z.1)
  have hr (i : ι) : ∀ j : Fin (F i).width, 0 < j.val →
      ∃ z, D z = (F i,j.val) ∧ towerRows S T J z = series ((F i).companion j) := by
    rcases hf i with he|he|he <;> rw [he] <;> intro j hj
    · have hj' : j.val < (s+4)/2 := j.isLt
      let k : I := ⟨j.val,hj,by omega⟩
      have h : S k = s := if_pos hj'
      refine ⟨(k,0),?_,?_⟩
      · change (Label.alternating (S k+1),j.val) = _
        rw [h]
      · change series (alternatingCompanion (S k+4) j.val) =
          series (alternatingCompanion (s+4) j.val)
        rw [h]
    · let k : I := ⟨j.val,hj,j.isLt⟩
      obtain ⟨b,hb⟩ : ∃ b : Fin 2, ![S k,T k] b = t := by
        by_cases h : k.val < (s+4)/2
        · exact ⟨1,show T k = t from if_pos h⟩
        · exact ⟨0,show S k = t from if_neg h⟩
      refine ⟨(k,b),?_,?_⟩
      · change (Label.alternating (![S k,T k] b+1),j.val) = _
        rw [hb]
      · change series (alternatingCompanion (![S k,T k] b+4) j.val) =
          series (alternatingCompanion (t+4) j.val)
        rw [hb]
    · have : j.val < 1 := j.isLt
      omega
  have hr' (i : PositiveRows F) : ∃ z, D z = (F i.val.1,i.val.2.val) ∧
      towerRows S T J z = series ((F i.val.1).companion i.val.2) := hr _ _ i.property
  choose e hD hY using hr'
  have hin : Function.Injective e := by
    rintro ⟨⟨a,i⟩,ha⟩ ⟨⟨b,j⟩,hb⟩ hij
    have hp := congrArg D hij
    rw [hD,hD] at hp
    have hab : a = b := hi (congrArg Prod.fst hp)
    subst b
    have hij' : i = j := Fin.ext (congrArg Prod.snd hp)
    subst j
    rfl
  apply space_of_positive hi
  simpa only [Function.comp_def,hY] using ht.comp e hin

/-- Both alternating spaces of exponents `s+4` and `t+4` together with
the alternating cubic. The two larger exponents can be in either order. -/
theorem three_alternating (s t : ℕ) (hst : s ≠ t) :
    SpaceIndependent (threeAlternating s t) := by
  have hi : Function.Injective (threeAlternating s t) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [threeAlternating,hst,hst.symm]
  rcases lt_or_gt_of_ne hst with h|h
  · apply alternating_spaces_of_pairs h hi
    intro i
    fin_cases i <;> simp [threeAlternating]
  · apply alternating_spaces_of_pairs h hi
    intro i
    fin_cases i <;> simp [threeAlternating]

/-- Two arbitrary distinct noncubic alternating solution spaces. -/
theorem alternating_spaces (s t : ℕ) (hst : s ≠ t) :
    SpaceIndependent ![Label.alternating (s+1), Label.alternating (t+1)] := by
  let e : Fin 2 → Fin 3 := ![0,1]
  have he : Function.Injective e := by decide
  have hl : ![Label.alternating (s+1), Label.alternating (t+1)] =
      threeAlternating s t ∘ e := by
    funext i
    fin_cases i <;> rfl
  rw [hl]
  exact (three_alternating s t hst).restrict e he

/-- Rational solution bases of three independently chosen minimal
recurrences, with arbitrary representatives of the sequence germs. -/
theorem three_minimal (s t : ℕ) (hst : s ≠ t)
    (Q : ∀ k, Fin ((threeAlternating s t k).width+1) → RatFunc ℂ)
    (hl : ∀ k, Q k (Fin.last _) ≠ 0) (hf : ∀ k, Ann (Q k) (threeAlternating s t k).source)
    (B : ∀ k, Module.Basis (Fin (threeAlternating s t k).width) ℚ (rationalSolutions (Q k)))
    (U : ∀ k, Fin (threeAlternating s t k).width → ℕ → ℚ)
    (hU : ∀ k i, (U k i : SequenceGerm) = (B k i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ k, Fin (threeAlternating s t k).width ↦ series (U i.1 i.2)) :=
  (three_alternating s t hst).minimal Q hl hf B U hU

end
end BinomialPowerSums.HalfBlocks
