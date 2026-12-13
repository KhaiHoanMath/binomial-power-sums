import BinomialPowerSums.LucasFamilySeeds
import BinomialPowerSums.PrimeJetBases

/-! # Independence of solution spaces over arbitrary minimal recurrences

The seed theorem includes every exponent simultaneously. This file
separates the remaining task at positive indices from change of basis
and change of rational sequence representatives. It yields joint
independence for an ordinary and an alternating space, with the option
of adjoining the alternating cubic as a third space.
-/

namespace BinomialPowerSums.LucasRelations

open CompanionJets PrimeJet Set AperySpace FactorCriterion
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

variable {ι : Type} {F : ι → Label}

/-- Joint independence of the indexed solution spaces in their
canonical companion bases. -/
def SpaceIndependent (F : ι → Label) : Prop :=
  AlgebraicIndependent (RatFunc ℂ)
    (fun i : Σ k, Fin (F k).width ↦ series ((F i.1).companion i.2))

/-- A result for the whole family restricts to any subfamily. -/
theorem SpaceIndependent.restrict {κ : Type} (h : SpaceIndependent F)
    (u : κ → ι) (hu : Function.Injective u) : SpaceIndependent (F ∘ u) := by
  let e (i : Σ k, Fin (F (u k)).width) : Σ k, Fin (F k).width := ⟨u i.1,i.2⟩
  have he : Function.Injective e := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h'
    have hab : a = b := hu (congrArg Sigma.fst h')
    subst b
    exact congrArg (Sigma.mk a) (Sigma.mk.inj h').2.eq
  exact AlgebraicIndependent.comp h e he

/-- Arbitrary rational bases and arbitrary representatives of their germs. -/
theorem SpaceIndependent.bases [Finite ι] (h : SpaceIndependent F)
    (B : ∀ k, Module.Basis (Fin (F k).width) ℚ (F k).solutions)
    (U : ∀ k, Fin (F k).width → ℕ → ℚ) (hU : ∀ k i, (U k i : SequenceGerm) = (B k i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ k, Fin (F k).width ↦ series (U i.1 i.2)) := by
  unfold SpaceIndependent at h
  apply independent_of_mem_adjoin h
  rintro ⟨k,j⟩
  refine series_mem_of_germ_mem_span (v := U k) ?_ _ (fun i ↦
    Algebra.subset_adjoin (mem_range_self (f := fun i : Σ k, Fin (F k).width ↦
      series (U i.1 i.2)) ⟨k,i⟩))
  let x : (F k).solutions := ⟨_, (F k).companion_mem j⟩
  refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨(B k).repr x, ?_⟩
  have he := congrArg (F k).solutions.subtype ((B k).sum_repr x)
  rw [map_sum] at he
  simpa only [hU,map_smul,Submodule.subtype_apply] using he

/-- A different minimal rational-function recurrence may be chosen for
each label, and a different basis and representative for each solution. -/
theorem SpaceIndependent.minimal [Finite ι] (h : SpaceIndependent F)
    (Q : ∀ k, Fin ((F k).width+1) → RatFunc ℂ)
    (hl : ∀ k, Q k (Fin.last _) ≠ 0) (hf : ∀ k, Ann (Q k) (F k).source)
    (B : ∀ k, Module.Basis (Fin (F k).width) ℚ (rationalSolutions (Q k)))
    (U : ∀ k, Fin (F k).width → ℕ → ℚ) (hU : ∀ k i, (U k i : SequenceGerm) = (B k i).val) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i : Σ k, Fin (F k).width ↦ series (U i.1 i.2)) := by
  have transfer (A : ι → Submodule ℚ SequenceGerm) (hA : A = fun k ↦ (F k).solutions)
      (C : ∀ k, Module.Basis (Fin (F k).width) ℚ (A k))
      (hC : ∀ k i, (U k i : SequenceGerm) = (C k i).val) :
      AlgebraicIndependent (RatFunc ℂ)
        (fun i : Σ k, Fin (F k).width ↦ series (U i.1 i.2)) := by
    subst A
    exact h.bases C U hC
  exact transfer (fun k ↦ rationalSolutions (Q k))
    (funext fun k ↦ (F k).solution_space _ (hl k) (hf k)) B hU

/-- The positive indices of a family. The alternating cube contributes
no such index. -/
abbrev PositiveRows (F : ι → Label) :=
  {i : Σ k, Fin (F k).width // 0 < i.2.val}

/-- It suffices to separate the positive rows over the field of the
derivatives of all seeds. -/
theorem space_of_positive (hi : Function.Injective F)
    (h : AlgebraicIndependent (field seeds)
      (fun i : PositiveRows F ↦ series ((F i.val.1).companion i.val.2))) :
    SpaceIndependent F := by
  let S := Σ k, Fin (F k).width
  let x (i : ι) := series ((F i).companion (F i).seedIndex)
  let y (i : PositiveRows F) := series ((F i.val.1).companion i.val.2)
  have hx : AlgebraicIndependent (RatFunc ℂ) x := seeds_independent.comp F hi
  have hxy : AlgebraicIndependent (RatFunc ℂ) (Sum.elim y x) := by
    apply hx.sumElim_of_tower (S := field seeds) _ h
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,IntermediateField.subset_adjoin _ _
      ⟨F i,(F i).seedIndex,rfl,0,rfl⟩⟩,rfl⟩
  let e (i : S) : PositiveRows F ⊕ ι :=
    if hi : 0 < i.2.val then Sum.inl ⟨i,hi⟩ else Sum.inr i.1
  let d : PositiveRows F ⊕ ι → S := Sum.elim Subtype.val (fun i ↦ ⟨i,(F i).seedIndex⟩)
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

/-- Independence when the nontrivial widths occur at distinct scales. -/
theorem space_of_distinct_scales (hi : Function.Injective F)
    (hs : ∀ i j, 1 < (F i).width → 1 < (F j).width → scale (F i) = scale (F j) → i = j) :
    SpaceIndependent F := by
  apply space_of_positive hi
  apply PrimeJet.companions_independent (fun i : PositiveRows F ↦ F i.val.1)
    (fun i ↦ i.val.2) (fun i ↦ i.property)
  rintro ⟨⟨a,u⟩,ha⟩ ⟨⟨b,v⟩,hb⟩ he
  have hab : a = b := hs a b (lt_of_le_of_lt ha u.isLt) (lt_of_le_of_lt hb v.isLt)
    (congrArg (fun z : ℕ ×ₗ ℕ ↦ (ofLex z).1) he)
  subst b
  have huv : u = v := Fin.ext (congrArg (fun z : ℕ ×ₗ ℕ ↦ (ofLex z).2) he)
  subst v
  rfl

/-- An ordinary and an alternating exponent, respectively `s+3` and `t+3`. -/
def mixed (s t : ℕ) : Fin 2 → Label := ![.ordinary s,.alternating t]

/-- The mixed pair together with the alternating cube. -/
def mixedDixon (s t : ℕ) : Fin 3 → Label := ![.ordinary s,.alternating t,.alternating 0]

theorem mixed_independent (s t : ℕ) : SpaceIndependent (mixed s t) := by
  apply space_of_distinct_scales
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [mixed]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [mixed,scale]

theorem mixedDixon_independent (s t : ℕ) (ht : 0 < t) : SpaceIndependent (mixedDixon s t) := by
  apply space_of_distinct_scales
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [mixedDixon,ht.ne',Ne.symm ht.ne']
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [mixedDixon,scale,Label.width]

end
end BinomialPowerSums.LucasRelations
