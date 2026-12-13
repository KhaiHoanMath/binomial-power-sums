import BinomialPowerSums.HalfTower
import BinomialPowerSums.LucasFamilySpacesFour
import BinomialPowerSums.TripleTheorem

/-! # Joining the two families at repeated positive indices

The first alternating index admits one row over all ordinary derivatives.
Above that index each alternating pair is independent over a field that
contains the entire ordinary family. We can therefore use both pairs at
each index above one. In particular the eleven prescribed jets of the
two cubics and ordinary quartic can be retained.
-/
namespace BinomialPowerSums.MixedPairs
open CompanionJets PrimeJet PrimeJet.SharedPrime Companions HalfBlocks QuarticJet
open scoped LaurentSeries RatFunc
noncomputable section

/-- All seed derivatives and all derivatives of the earlier alternating
and ordinary rows in their recurrence ranges. -/
def below (j : ℕ) := seeds ∪ earlier (.alternating 0) j

private theorem mono {j k : ℕ} (hjk : j ≤ k) : below j ⊆ below k := by
  rintro y (h | ⟨f,i,u,hu,hi,d,rfl⟩)
  · exact .inl h
  refine .inr ⟨f,i,u,hu,hi.trans_le ?_,d,rfl⟩
  rcases hjk.eq_or_lt with rfl|h
  · exact le_rfl
  · exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,h⟩))

private theorem alt_mem {s i j : ℕ} (hi : i < (s+4)/2) (hij : i < j) :
    series (alternatingCompanion (s+4) i) ∈ below j := by
  let k : Fin (Label.alternating (s+1)).width := ⟨i,hi⟩
  exact .inr ⟨_,k,_,companion_row _ _,Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,hij⟩),0,rfl⟩

variable {ι : Type} {x : ι → L}

private theorem attach {κ : Type} {y : κ → L} {B : Set L}
    (hx : AlgebraicIndependent K x) (hm : ∀ i, x i ∈ B)
    (hy : AlgebraicIndependent (field B) y) :
    AlgebraicIndependent K (Sum.elim y x) := by
  apply hx.sumElim_of_tower (S := field B) _ hy
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ (hm i)⟩,rfl⟩

/-- Two alternating values at each index j = i + 2. Their exponents
are S i + 4 and T i + 4. -/
abbrev alternatingTail (S T : ℕ → ℕ) := towerRows S T (fun i ↦ i+2)

theorem alternating_tail (S T : ℕ → ℕ) (hst : ∀ i, S i < T i)
    (hw : ∀ i, i+2 < (S i+4)/2) :
    AlgebraicIndependent (field (below 2)) (alternatingTail S T) := by
  refine independent_by_rank (κ := Fin 2) id Function.injective_id
    (fun i k ↦ alternatingTail S T (i,k)) (field (below 2))
    (fun i ↦ field (below (i+2))) ?_ ?_ ?_
  · exact fun i ↦ IntermediateField.adjoin.mono _ _ _ (mono (by omega))
  · intro i
    have he : (fun k ↦ alternatingTail S T (i,k)) =
        ![series (alternatingCompanion (S i+4) (i+2)),
          series (alternatingCompanion (T i+4) (i+2))] := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    exact higher_pair (s := S i+3) (t := T i+3) (by omega)
      (Nat.add_lt_add_right (hst i) 3) (by omega) (hw i)
  · intro i b hb k
    change b < i at hb
    apply IntermediateField.subset_adjoin
    have hw' := hw b
    have hs' := hst b
    fin_cases k
    · exact alt_mem (s := S b) (i := b+2) hw' (by omega)
    · exact alt_mem (s := T b) (i := b+2) (by omega) (by omega)

/-- Include one first alternating row of exponent a+4, and two
alternating rows at every higher index, over an independent collection
of ordinary rows and seeds. -/
theorem append_alternating_pairs (hx : AlgebraicIndependent K x)
    (hm : ∀ i, x i ∈ below 1)
    (a : ℕ) (S T : ℕ → ℕ) (hst : ∀ i, S i < T i) (hw : ∀ i, i+2 < (S i+4)/2) :
    AlgebraicIndependent K (Sum.elim (alternatingTail S T)
      (Sum.elim (fun _ : Unit ↦ series (alternatingCompanion (a+4) 1)) x)) := by
  let f := Label.alternating (a+1)
  let j : Fin f.width := ⟨1,by simp only [f,Label.width]; omega⟩
  have ha : AlgebraicIndependent (field (below 1))
      (fun _ : Unit ↦ series (alternatingCompanion (a+4) 1)) :=
    algebraicIndependent_unique_type_iff.mpr
      ((companion_row f j).transcendental (show 0 < j.val by exact Nat.zero_lt_succ 0)
        (Set.Subset.refl _))
  apply attach (attach hx hm ha) _ (alternating_tail S T hst hw)
  rintro (_|i)
  · exact alt_mem (s := a) (i := 1) (by omega) (by decide)
  · exact mono (by decide : 1 ≤ 2) (hm i)

/-- Two ordinary rows of exponents P i + 3 and Q i + 3 at index i+b+1. -/
def ordinaryTail (b : ℕ) (P Q : ℕ → ℕ) (z : ℕ × Fin 2) : L :=
  block (P z.1+2) (Q z.1+2) (z.1+b) z.2

theorem ordinary_tail (b : ℕ) (P Q : ℕ → ℕ) (hpq : ∀ i, P i < Q i) :
    AlgebraicIndependent (field (seeds ∪ lower (b+1))) (ordinaryTail b P Q) := by
  refine independent_by_rank (κ := Fin 2) id Function.injective_id
    (fun i k ↦ ordinaryTail b P Q (i,k)) (field (seeds ∪ lower (b+1)))
    (fun i ↦ field (seeds ∪ lower (i+b+1))) ?_ ?_ ?_
  · intro i
    apply IntermediateField.adjoin.mono
    rintro y (h|⟨s,j,d,hj,rfl⟩)
    · exact .inl h
    · exact .inr ⟨s,j,d,by omega,rfl⟩
  · intro i
    exact ordinary_pair_over_lower (s := P i+2) (t := Q i+2) (j := i+b+1)
      (by omega) (Nat.add_lt_add_right (hpq i) 2) (by omega)
  · intro i l hl k
    change l < i at hl
    apply IntermediateField.subset_adjoin
    fin_cases k
    · exact .inr ⟨P l+2,l+b+1,0,by omega,rfl⟩
    · exact .inr ⟨Q l+2,l+b+1,0,by omega,rfl⟩

private theorem ordinary_mem {s j : ℕ} (h : j < (s+4)/2) (d : ℕ) :
    jet (ordinaryCompanion (s+3) j) d ∈ below 1 := by
  let k : Fin (Label.ordinary s).width := ⟨j,h⟩
  exact .inr ⟨_,k,_,companion_row _ _,Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : 1 < 2)),d,rfl⟩

def combined (x : ι → L) (b a : ℕ) (P Q S T : ℕ → ℕ) :=
  Sum.elim (alternatingTail S T)
    (Sum.elim (fun _ : Unit ↦ series (alternatingCompanion (a+4) 1))
      (Sum.elim (ordinaryTail b P Q) x))

theorem combine (b a : ℕ) (P Q S T : ℕ → ℕ) (hpq : ∀ i, P i < Q i)
    (hu : ∀ i, i+b+1 < (P i+4)/2) (hst : ∀ i, S i < T i) (hw : ∀ i, i+2 < (S i+4)/2)
    (hx : AlgebraicIndependent K x) (hm : ∀ i, x i ∈ seeds ∪ lower (b+1))
    (hb : ∀ i, x i ∈ below 1) :
    AlgebraicIndependent K (combined x b a P Q S T) := by
  apply append_alternating_pairs (attach hx hm (ordinary_tail b P Q hpq)) _ a S T hst hw
  rintro (⟨i,k⟩|i)
  · have h₁ := hu i
    have h₂ := hpq i
    fin_cases k
    · exact ordinary_mem (s := P i) (j := i+b+1) h₁ 0
    · exact ordinary_mem (s := Q i) (j := i+b+1) (by omega) 0
  · exact hb i

/-- All seeds of both families and four rows at every index j ≥ 2,
with two ordinary rows and one alternating row at index one. -/
theorem with_all_seeds (a : ℕ) (P Q S T : ℕ → ℕ) (hpq : ∀ i, P i < Q i)
    (hu : ∀ i, i+1 < (P i+4)/2) (hst : ∀ i, S i < T i) (hw : ∀ i, i+2 < (S i+4)/2) :
    AlgebraicIndependent K (combined
      (fun f : Label ↦ series (f.companion f.seedIndex)) 0 a P Q S T) := by
  apply combine 0 a P Q S T hpq hu hst hw LucasRelations.seeds_independent
  · exact fun f ↦ .inl ⟨f,f.seedIndex,rfl,0,rfl⟩
  · exact fun f ↦ .inl ⟨f,f.seedIndex,rfl,0,rfl⟩

def initial (z : JetIndex triple) : L := derivatives z.1 z.2.val

private theorem initial_mem_both (z : JetIndex triple) :
    initial z ∈ seeds ∪ lower 2 ∧ initial z ∈ below 1 := by
  obtain ⟨⟨⟨l,hl⟩,j⟩,k⟩ := z
  rcases show l = .ordinary 0 ∨ l = .ordinary 1 ∨ l = .alternating 0 from hl with rfl|rfl|rfl
  · have h : j.val < 2 := j.isLt
    exact ⟨.inr ⟨2,j.val,k.val,h,rfl⟩,ordinary_mem (s := 0) (j := j.val) h k.val⟩
  · have h : j.val < 2 := j.isLt
    exact ⟨.inr ⟨3,j.val,k.val,h,rfl⟩,ordinary_mem (s := 1) (j := j.val) h k.val⟩
  · have h : j.val < 1 := j.isLt
    have hs : jet ((Label.alternating 0).companion j) k.val ∈ seeds :=
      ⟨_,j,by omega,k.val,rfl⟩
    exact ⟨.inl hs,.inl hs⟩

/-- All eleven prescribed jets, one first alternating companion of any
exponent at least four, and two ordinary and two alternating companions
at every index at least two, with exponents allowed to vary. -/
theorem with_eleven_jets (a : ℕ) (P Q S T : ℕ → ℕ) (hpq : ∀ i, P i < Q i)
    (hu : ∀ i, i+2 < (P i+4)/2) (hst : ∀ i, S i < T i) (hw : ∀ i, i+2 < (S i+4)/2) :
    AlgebraicIndependent K (combined initial 1 a P Q S T) := by
  have hi : AlgebraicIndependent K initial :=
    Triple.eleven_jet_basis.1.1.map' (f := (jetField triple).val) (jetField triple).val.injective
  exact combine 1 a P Q S T hpq hu hst hw hi
    (fun i ↦ (initial_mem_both i).1) (fun i ↦ (initial_mem_both i).2)

/-- For j ≥ 1 the largest ordinary index is j precisely at exponents
2j+1 and 2j+2. For the alternating family they are 2j+2 and 2j+3. -/
theorem last_indices (j s : ℕ) :
    ((Label.ordinary s).width = j+1 ↔ s+3 = 2*j+1 ∨ s+3 = 2*j+2) ∧
    ((Label.alternating s).width = j+1 ↔ s+3 = 2*j+2 ∨ s+3 = 2*j+3) := by
  simp only [Label.width]
  omega

/-- Every seed and every last positive companion except one of the
alternating exponents four and five. Choose the one to include by a. -/
theorem last_with_seeds (a : Fin 2) :
    AlgebraicIndependent K (combined (fun f : Label ↦ series (f.companion f.seedIndex))
      0 a.val (fun i ↦ 2*i) (fun i ↦ 2*i+1) (fun i ↦ 2*i+2) (fun i ↦ 2*i+3)) :=
  with_all_seeds _ _ _ _ _ (fun i ↦ by omega) (fun i ↦ by omega)
    (fun i ↦ by omega) (fun i ↦ by omega)

/-- Start instead with the eleven prescribed jets. They already
contain the last ordinary companions at exponents three and four. -/
theorem last_with_eleven_jets (a : Fin 2) :
    AlgebraicIndependent K (combined initial 1 a.val
      (fun i ↦ 2*i+2) (fun i ↦ 2*i+3) (fun i ↦ 2*i+2) (fun i ↦ 2*i+3)) :=
  with_eleven_jets _ _ _ _ _ (fun i ↦ by omega) (fun i ↦ by omega)
    (fun i ↦ by omega) (fun i ↦ by omega)

end
end BinomialPowerSums.MixedPairs
