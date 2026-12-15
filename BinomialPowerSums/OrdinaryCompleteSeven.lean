import BinomialPowerSums.OrdinaryCompleteOmission

/-!
# Both signs through exponent seven

There are 25 canonical rows for exponents three to seven. We can keep
all fourteen ordinary rows, all five signed seeds, both second signed
rows and at least three of the four first signed rows. The proof does
not specify which of the four first signed rows is left out.
-/

namespace BinomialPowerSums.Coincident.DigitTangent.Triples.Seven

open PrimeJet SharedPrime CompanionJets Companions LucasRelations MixedSpaces
open scoped LaurentSeries RatFunc
noncomputable section
local notation "L" => LaurentSeries ℂ
local notation "K" => RatFunc ℂ

def label : Bool × Fin 5 → Label
  | (false,i) => .ordinary i.val
  | (true,i) => .alternating i.val

abbrev All := Σ u : Bool × Fin 5, Fin (label u).width

def value (z : All) : L := series ((label z.1).companion z.2)

/-- The index `k` represents the signed exponent `k + 4`. -/
abbrev Kept (k : Fin 4) :=
  {z : All // z.1.1 = true → z.1.2.val = k.val+1 → z.2.val ≠ 1}

theorem all_count : Fintype.card All = 25 := by decide

set_option maxHeartbeats 600000 in
theorem kept_count (k : Fin 4) : Fintype.card (Kept k) = 24 := by
  fin_cases k <;> decide

private def three (i : Fin 3) := i.val+2

abbrev Slots (k : Fin 4) := (Unit × Fin 2) ⊕ ({l : Fin 4 // l ≠ k} ⊕ FamilyIndex)

def position (k : Fin 4) : Slots k ⊕ Label → Label × ℕ
  | .inl (.inl (_,u)) => (.alternating (u.val+3),2)
  | .inl (.inr (.inl l)) => (.alternating (l.val.val+1),1)
  | .inl (.inr (.inr z)) => (.ordinary (ordinaryTag three z).1,(ordinaryTag three z).2)
  | .inr f => (f,0)

private theorem positions : ∃ k, AlgebraicIndependent K (fun i ↦ entry (position k i)) := by
  obtain ⟨k,h⟩ := signed_pairs_except_one three (by decide)
    (fun _ _ h ↦ Nat.add_lt_add_right h 2)
    (fun i : Fin 4 ↦ i.val+4) (fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h))
    (fun _ ↦ by omega) (fun _ : Unit ↦ 2) (fun _ ↦ 3) (fun _ ↦ 2)
    (fun _ ↦ by decide) (fun _ ↦ by decide) (fun _ _ _ ↦ Subsingleton.elim ..)
    (fun _ ↦ by decide)
  have hsum := seeds_independent.sumElim_of_tower (S:=field seeds) (by
    rintro _ ⟨f,rfl⟩
    exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩) h
  refine ⟨k,?_⟩
  convert hsum using 1
  funext z
  rcases z with ((⟨u,v⟩ | (l|j))|f)
  · fin_cases v <;> rfl
  · rfl
  · rfl
  · cases f <;> rfl

private theorem ordinary_present (k : Fin 4) (i : Fin 5)
    (j : Fin (Label.ordinary i.val).width) (hj : 0 < j.val) :
    (Label.ordinary i.val,j.val) ∈ Set.range (position k) := by
  have ht : j.val < (i.val+4)/2 := j.isLt
  by_cases h : i.val < 2
  · exact ⟨.inl (.inr (.inr (.inl ⟨i.val,h⟩))),Prod.ext rfl (by
      change 1 = j.val
      omega)⟩
  let l : Fin 3 := ⟨i.val-2,by omega⟩
  have hl : three l = i.val := Nat.sub_add_cancel (by omega)
  by_cases hj' : j.val ≤ 2
  · refine ⟨.inl (.inr (.inr (.inr (.inr (l,⟨j.val-1,by omega⟩))))),?_⟩
    exact Prod.ext (congrArg Label.ordinary hl) (Nat.sub_add_cancel hj)
  have hi : i.val = 4 := by omega
  refine ⟨.inl (.inr (.inr (.inr (.inl (0,1))))),?_⟩
  exact Prod.ext (congrArg Label.ordinary hi.symm) (by change 3 = j.val; omega)

private theorem signed_present (k : Fin 4) (i : Fin 5)
    (j : Fin (Label.alternating i.val).width) (hj : 0 < j.val)
    (hk : i.val = k.val+1 → j.val ≠ 1) :
    (Label.alternating i.val,j.val) ∈ Set.range (position k) := by
  have ht : j.val < (i.val+3)/2 := j.isLt
  by_cases h : j.val = 1
  · let l : Fin 4 := ⟨i.val-1,by omega⟩
    have hl : l.val+1=i.val := Nat.sub_add_cancel (by omega)
    have hn : l ≠ k := by
      intro he
      apply hk _ h
      rw [← he,hl]
    exact ⟨.inl (.inr (.inl ⟨l,hn⟩)),Prod.ext (congrArg Label.alternating hl) h.symm⟩
  refine ⟨.inl (.inl ((),⟨i.val-3,by omega⟩)),?_⟩
  exact Prod.ext (congrArg Label.alternating (Nat.sub_add_cancel (by omega : 3 ≤ i.val)))
    (by change 2 = j.val; omega)

private theorem present (k : Fin 4) (z : Kept k) :
    (label z.val.1,z.val.2.val) ∈ Set.range (position k) := by
  obtain ⟨⟨⟨b,i⟩,j⟩,h⟩ := z
  by_cases hj : 0 < j.val
  · cases b
    · exact ordinary_present _ _ _ hj
    · exact signed_present _ _ _ hj (h rfl)
  exact ⟨.inr (label (b,i)),Prod.ext rfl (Nat.eq_zero_of_not_pos hj).symm⟩

theorem label_injective : Function.Injective label := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  cases b <;> cases c <;> simp [label] at h ⊢ <;> exact Fin.ext h

/-- A single exclusion, restricted to the first signed row at an
exponent from four to seven, suffices in the full two-sign list. -/
theorem independent : ∃ k, AlgebraicIndependent K (fun z : Kept k ↦ value z.val) := by
  obtain ⟨k,hk⟩ := positions
  have hp (z : Kept k) : ∃ i, position k i = (label z.val.1,z.val.2.val) := present k z
  choose f hf using hp
  have hi : Function.Injective f := by
    rintro ⟨⟨a,i⟩,ha⟩ ⟨⟨b,j⟩,hb⟩ h
    have he := congrArg (position k) h
    rw [hf,hf] at he
    have hab : a = b := label_injective (congrArg Prod.fst he)
    subst b
    have hij : i = j := Fin.ext (congrArg Prod.snd he)
    subst j
    rfl
  refine ⟨k,?_⟩
  simpa only [Function.comp_def,hf,entry_eq,value] using hk.comp f hi

def generated := IntermediateField.adjoin K (Set.range value)

theorem trdeg_lower : 24 ≤ Algebra.trdeg K generated := by
  obtain ⟨k,hk⟩ := independent
  let y : Kept k → generated := fun z ↦
    ⟨value z.val,IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩
  have h : AlgebraicIndependent K y := AlgebraicIndependent.of_comp generated.val hk
  have ht := h.cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype,kept_count] at ht
  exact ht

def generators (z : All) : generated :=
  ⟨value z,IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩

theorem generators_top : IntermediateField.adjoin K (Set.range generators) = ⊤ := by
  apply generated.lift_injective
  rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← Set.range_comp]
  rfl

private theorem generators_algebraic :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range generators)) generated :=
  IntermediateField.isAlgebraic_adjoin_iff_top.mp (by rw [generators_top]; infer_instance)

theorem trdeg_upper : Algebra.trdeg K generated ≤ 25 := by
  have := generators_algebraic
  have h := (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range generators)).trans
    Cardinal.mk_range_le
  rw [Cardinal.mk_fintype,all_count] at h
  exact h

/-- Equality at the upper endpoint is precisely the simultaneous
companion assertion through exponent seven. -/
theorem trdeg_eq_iff : Algebra.trdeg K generated = 25 ↔ SpaceIndependent label := by
  constructor
  · intro h
    have := generators_algebraic
    have hi := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K generators
      (by rw [Cardinal.mk_fintype,all_count,h]; norm_num)
    exact hi.1.map' (f:=generated.val) Subtype.val_injective
  · intro h
    have hi : AlgebraicIndependent K generators :=
      AlgebraicIndependent.of_comp generated.val h
    have ht := hi.cardinalMk_le_trdeg
    rw [Cardinal.mk_fintype,all_count] at ht
    exact le_antisymm trdeg_upper ht

end
end BinomialPowerSums.Coincident.DigitTangent.Triples.Seven
