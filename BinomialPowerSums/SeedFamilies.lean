import BinomialPowerSums.SeedPair

/-! # Independence of representatives of the minimal recurrences

An ordinary and an alternating space can be joined once their seeds
are independent. The distinct first exceptional indices separate the
positive companions. In particular the Dixon space can be joined to
either the cubic or the quartic ordinary space.
-/

namespace BinomialPowerSums.LucasRelations
open CompanionJets Companions PrimeJet Set AperySpace FactorCriterion
open scoped LaurentSeries RatFunc
noncomputable section

theorem minimal_basis (f : Label) (Q : Fin (f.width+1) → RatFunc ℂ)
    (hl : Q (Fin.last _) ≠ 0) (hf : Ann Q f.source)
    (B : Module.Basis (Fin f.width) ℚ (rationalSolutions Q))
    (U : Fin f.width → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) = (B i).val) :
    AlgebraicIndependent (RatFunc ℂ) (fun i ↦ series (U i)) := by
  revert hU
  revert B
  rw [f.solution_space Q hl hf]
  intro B hU
  exact representatives_independent f B U hU

theorem combine {κ : Type} (F : κ → Label)
    (hs : Function.Injective (fun i ↦ scale (F i)))
    (hx : AlgebraicIndependent (RatFunc ℂ)
      (fun i ↦ series ((F i).companion (F i).seedIndex))) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ k, Fin (F k).width ↦ series ((F i.1).companion i.2)) := by
  let S := Σ k, Fin (F k).width
  let I := {i : S // 0 < i.2.val}
  let x (i : κ) := series ((F i).companion (F i).seedIndex)
  have hm (i : κ) : x i ∈ field seeds :=
    IntermediateField.subset_adjoin _ _ ⟨F i, (F i).seedIndex, rfl, 0, rfl⟩
  let L (i : I) := F i.val.1
  let J (i : I) : Fin (L i).width := i.val.2
  let y (i : I) := series ((L i).companion (J i))
  have hd : Function.Injective (fun i ↦ stage (L i) (J i).val) := by
    rintro ⟨⟨a,u⟩,ha⟩ ⟨⟨b,v⟩,hb⟩ he
    have hab : a = b := hs (congrArg (fun z : ℕ ×ₗ ℕ ↦ (ofLex z).1) he)
    subst b
    have huv : u = v := Fin.ext (congrArg (fun z : ℕ ×ₗ ℕ ↦ (ofLex z).2) he)
    subst v
    rfl
  have hxy : AlgebraicIndependent (RatFunc ℂ) (Sum.elim y x) :=
    seeds_and_rows hx hm L J _ (fun i ↦ companion_row _ _) (fun i ↦ i.property) hd
  let e (i : S) : I ⊕ κ :=
    if hi : 0 < i.2.val then Sum.inl ⟨i,hi⟩ else Sum.inr i.1
  let d : I ⊕ κ → S := Sum.elim Subtype.val (fun i ↦ ⟨i,(F i).seedIndex⟩)
  have he (i : S) : d (e i) = i := by
    obtain ⟨k,j⟩ := i
    unfold e
    split
    · rfl
    · rename_i h
      have hj : (F k).seedIndex = j := Fin.ext (show 0 = j.val by dsimp at h; omega)
      exact congrArg (Sigma.mk k) hj
  let Y (i : S) := series ((F i.1).companion i.2)
  change AlgebraicIndependent _ Y
  have hfun : Y = (Sum.elim y x) ∘ e := by
    funext i
    conv_lhs => rw [← he i]
    change Y (d (e i)) = Sum.elim y x (e i)
    cases e i <;> rfl
  rw [hfun]
  exact hxy.comp e (Function.LeftInverse.injective (g := d) he)

/-- Every basis can be changed separately, including arbitrary choices of
representatives of the rational solution germs. -/
theorem combine_bases {κ : Type} [Finite κ] (F : κ → Label)
    (hs : Function.Injective (fun i ↦ scale (F i)))
    (hx : AlgebraicIndependent (RatFunc ℂ)
      (fun i ↦ series ((F i).companion (F i).seedIndex)))
    (B : ∀ k, Module.Basis (Fin (F k).width) ℚ (F k).solutions)
    (U : ∀ k, Fin (F k).width → ℕ → ℚ) (hU : ∀ k i, (U k i : SequenceGerm) = (B k i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ k, Fin (F k).width ↦ series (U i.1 i.2)) := by
  apply independent_of_mem_adjoin (combine F hs hx)
  rintro ⟨k,j⟩
  refine series_mem_of_germ_mem_span (v := U k) ?_ _ (fun i ↦
    Algebra.subset_adjoin (mem_range_self (f:=fun i : Σ k, Fin (F k).width ↦
      series (U i.1 i.2)) ⟨k,i⟩))
  let x : (F k).solutions := ⟨_, (F k).companion_mem j⟩
  refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨(B k).repr x, ?_⟩
  have he := congrArg (F k).solutions.subtype ((B k).sum_repr x)
  rw [map_sum] at he
  simpa only [hU, map_smul, Submodule.subtype_apply] using he

/-- Ordinary exponent s+3 paired with the normalized alternating cube. -/
def pairLabels (s : ℕ) : Fin 2 → Label := ![.ordinary s,.alternating 0]

theorem pair_bases (s : ℕ) (hs : s ≤ 1)
    (B : ∀ k, Module.Basis (Fin (pairLabels s k).width) ℚ (pairLabels s k).solutions)
    (U : ∀ k, Fin (pairLabels s k).width → ℕ → ℚ)
    (hU : ∀ k i, (U k i : SequenceGerm) = (B k i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ k, Fin (pairLabels s k).width ↦ series (U i.1 i.2)) := by
  refine combine_bases (pairLabels s) ?_ ?_ B U hU
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [pairLabels,scale]
  · have he : (fun i ↦ series ((pairLabels s i).companion (pairLabels s i).seedIndex)) =
        ![series (fun n ↦ (ordinary (s+3) n : ℚ)),series (fun n ↦ (alternating 3 n : ℚ))] := by
      funext i
      fin_cases i
      · change series (ordinaryCompanion (s+3) 0) = _
        rw [show ordinaryCompanion (s+3) 0 = (fun n ↦ (ordinary (s+3) n : ℚ)) by ext n; simp]
        rfl
      · change series (alternatingCompanion 3 0) = _
        rw [show alternatingCompanion 3 0 = (fun n ↦ (alternating 3 n : ℚ)) by ext n; simp]
        rfl
    rw [he]
    exact ordinary_dixon_seeds (by omega) (by omega)

end
end BinomialPowerSums.LucasRelations
