import BinomialPowerSums.PrimeJetCubicPair

/-! # An independent family meeting every exponent

Start with the six selected jets at the two cubic labels. A row with
positive index from either family can be added for each later distinct
stage. In particular one can take the last ordinary companion at every
odd exponent from five on and the last alternating companion at every
even exponent from four on.
-/

namespace BinomialPowerSums.PrimeJet
open CompanionJets CubicPair Set
open scoped LaurentSeries RatFunc
noncomputable section

abbrev six : JetIndex labels → LaurentSeries ℂ :=
  (jetField labels).val ∘ jetTuple labels

/-- Different indices in one family have to be at different positive
stages. The ordinary index one already occurs among the cubic jets. -/
theorem extend_cubes {ι : Type*} (F : ι → Label) (J : ∀ i, Fin (F i).width)
    (U : ι → ℕ → ℚ) (hU : ∀ i, Row (F i) (J i) (U i))
    (hpos : ∀ i, 0 < (J i).val)
    (hl : ∀ i, stage (.ordinary 0) 1 < stage (F i) (J i).val)
    (hd : Function.Injective (fun i ↦ stage (F i) (J i).val)) :
    AlgebraicIndependent (RatFunc ℂ) (Sum.elim (fun i ↦ series (U i)) six) := by
  let S := rows (derivatives (t:=labels)) univ
  have hS (i : ι) : S ⊆ seeds ∪ earlier (F i) (J i).val := by
    rintro _ ⟨⟨⟨f,hf⟩,j⟩,_,d,rfl⟩
    by_cases h : j.val = 0
    · exact Or.inl ⟨f,j,h,d,rfl⟩
    rcases show f = .ordinary 0 ∨ f = .alternating 0 from hf with rfl|rfl
    · have hj : j.val = 1 := by
        have : j.val < 2 := j.isLt
        omega
      exact Or.inr ⟨.ordinary 0,j,_,companion_row _ _,by rw [hj]; exact hl i,d,rfl⟩
    · have : j.val < 1 := j.isLt
      omega
  have h := rows_independent_over F J U hU hpos hd hS
  have hi : AlgebraicIndependent (RatFunc ℂ) six :=
    CubicPair.transcendence_basis.1.map' (f := (jetField labels).val) Subtype.val_injective
  refine hi.sumElim_of_tower (S:=field S) ?_ h
  rintro _ ⟨i,rfl⟩
  exact ⟨jetTuple labels i,rfl⟩

/-- One label for each exponent greater than three. -/
def tailLabel : ℕ ⊕ ℕ → Label
  | .inl n => .ordinary (2*n+2)
  | .inr n => .alternating (2*n+1)

def tailIndex : (a : ℕ ⊕ ℕ) → Fin (tailLabel a).width
  | .inl n => ⟨n+2,by simp only [tailLabel, Label.width]; omega⟩
  | .inr n => ⟨n+1,by simp only [tailLabel, Label.width]; omega⟩

theorem tail_exponents (r : ℕ) (hr : 4 ≤ r) :
    ∃ a, (tailLabel a).exponent = r ∧ (tailIndex a).val + 1 = (tailLabel a).width := by
  by_cases h : r % 2 = 0
  · refine ⟨.inr ((r-4)/2), ?_⟩
    simp only [tailLabel,tailIndex,Label.exponent,Label.width]
    omega
  · refine ⟨.inl ((r-5)/2), ?_⟩
    simp only [tailLabel,tailIndex,Label.exponent,Label.width]
    omega

theorem all_exponents :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun a ↦ series ((tailLabel a).companion (tailIndex a))) six) := by
  refine extend_cubes tailLabel tailIndex _ (fun a ↦ companion_row _ _) ?_ ?_ ?_
  · rintro (a|a) <;> simp [tailIndex]
  · rintro (a|a) <;> simp only [stage,Prod.Lex.toLex_lt_toLex,scale,tailIndex,tailLabel]
    · exact Or.inr ⟨trivial,by omega⟩
    · exact Or.inl (by decide)
  · intro a b h
    have hs := congrArg (fun z : ℕ ×ₗ ℕ ↦ (ofLex z).1) h
    have hj := congrArg (fun z : ℕ ×ₗ ℕ ↦ (ofLex z).2) h
    cases a <;> cases b <;>
      simp [stage,scale,tailLabel,tailIndex] at hs hj ⊢ <;> omega

end
end BinomialPowerSums.PrimeJet
