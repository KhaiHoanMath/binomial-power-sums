import BinomialPowerSums.SignedPrescribedFirstStage

/-! # First alternating recovery with an independent invariant family

The first parabolic operation must preserve both the unused reduced
velocities and an arbitrary fixed coefficient family. This file keeps
that fixed family explicitly in the algebraically independent tuple.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open PowerSeries PrimeJet CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

private theorem differences_over_field {K F ι : Type*}
    [Field K] [Field F] [Algebra K F] [Finite ι]
    (a : F) (y : ι → F)
    (h : AlgebraicIndependent K (fun o : Option ι ↦ o.elim a y)) :
    AlgebraicIndependent K (fun i ↦ y i-a) := by
  have h' : AlgebraicIndependent K
      (fun o : Option ι ↦ o.elim a (fun i ↦ y i-a)) := by
    apply independent_of_mem_adjoin h
    let A := Algebra.adjoin K
      (Set.range fun o : Option ι ↦ o.elim a (fun i ↦ y i-a))
    have hm (o : Option ι) : o.elim a (fun i ↦ y i-a) ∈ A :=
      Algebra.subset_adjoin (Set.mem_range_self o)
    rintro (_|i)
    · exact hm none
    · change y i ∈ A
      have hh := A.add_mem (hm (some i)) (hm none)
      simpa only [Option.elim_some,Option.elim_none,sub_add_cancel] using hh
  exact h'.comp Option.some (Option.some_injective ι)

/-- Recover all first-index coordinates while retaining every supplied
half-prime invariant in the same independent family. -/
theorem first_coordinates_with_invariants {ι κ : Type*} [Finite ι] [Finite κ]
    (s : ι → ℕ) (hs : ∀ i,3 ≤ s i)
    (w : κ → ℚ⟦X⟧) (hw : ∀ a,HalfBlocks.First (w a) 0)
    (hi : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (halfReduced (s i)))
        (fun a ↦ rationalLift (w a)))) :
    AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (coordinate (s i) 1))
        (fun a ↦ rationalLift (w a))) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let : IsEmpty ι := h
    convert hi using 1
    funext z
    cases z with
    | inl i => exact isEmptyElim i
    | inr a => rfl
  | inr h =>
    let : Nonempty ι := h
    let a : ι := Classical.choice h
    let τ := {i : ι // i≠a}
    let e : Option τ ≃ ι := Equiv.optionSubtypeNe a
    have hr := SeedInvariantScalars.independent_of_joint w hi
    have hr' : AlgebraicIndependent (SeedInvariantScalars.extendedField w)
        (fun o : Option τ ↦ o.elim (rationalLift (halfReduced (s a)))
          (fun i ↦ rationalLift (halfReduced (s i.val)))) := by
      convert hr.comp e e.injective using 1
      funext o
      cases o <;> rfl
    have hd : AlgebraicIndependent (SeedInvariantScalars.extendedField w)
        (fun i : τ ↦ rationalLift (differences (s a) (fun i : τ ↦ s i.val) i)) := by
      simpa only [differences,map_sub] using differences_over_field _ _ hr'
    have hp := relative_first_coordinates_general w hw (s a) (fun i : τ ↦ s i.val)
      (hs a) (fun i ↦ hs i.val) hd
    have ho : AlgebraicIndependent (SeedInvariantScalars.extendedField w)
        (fun o : Option τ ↦ o.elim (rationalLift (coordinate (s a) 1))
          (fun i ↦ rationalLift (coordinate (s i.val) 1))) := by
      apply independent_of_mem_adjoin hp
      let A := Algebra.adjoin (SeedInvariantScalars.extendedField w)
        (Set.range fun o : Option τ ↦ o.elim (rationalLift (coordinate (s a) 1))
          (fun i ↦ rationalLift (coordinate (s i.val) 1)))
      have hm (o : Option τ) : o.elim (rationalLift (coordinate (s a) 1))
          (fun i ↦ rationalLift (coordinate (s i.val) 1)) ∈ A :=
        Algebra.subset_adjoin (Set.mem_range_self o)
      rintro (_|i)
      · exact hm none
      · change rationalLift (coordinate (s i.val) 1-coordinate (s a) 1) ∈ A
        rw [map_sub]
        exact A.sub_mem (hm (some i)) (hm none)
    have hx : AlgebraicIndependent (SeedInvariantScalars.extendedField w)
        (fun i ↦ rationalLift (coordinate (s i) 1)) := by
      apply (algebraicIndependent_equiv e).mp
      convert ho using 1
      funext o
      cases o <;> rfl
    have hwi := hi.comp Sum.inr Sum.inr_injective
    have hm : Set.range (fun i ↦ rationalLift (w i)) ⊆
        Set.range (algebraMap (SeedInvariantScalars.extendedField w) L) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem w i⟩,rfl⟩
    exact hwi.sumElim_of_tower (S:=SeedInvariantScalars.extendedField w) hm hx

/-- Replace a first-index subfamily while keeping both a nonempty
future velocity family and every supplied fixed invariant. -/
theorem first_replace_mixed_with_invariants {ι κ τ : Type*}
    [Finite ι] [Finite κ] [Finite τ] [Nonempty κ]
    (x y : ι → ℚ⟦X⟧) (v : κ → ℚ⟦X⟧) (w : τ → ℚ⟦X⟧)
    (hx : ∀ i,First 1 (x i) (y i))
    (hy : ∀ i,First 1 (y i) 2) (hv : ∀ i,First 1 (v i) 2)
    (hw : ∀ a,HalfBlocks.First (w a) 0)
    (hi : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (y i))
        (Sum.elim (fun i ↦ rationalLift (v i)) (fun a ↦ rationalLift (w a))))) :
    AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (x i))
        (Sum.elim (fun i ↦ rationalLift (v i)) (fun a ↦ rationalLift (w a)))) := by
  classical
  let a : κ := Classical.choice inferInstance
  let future : κ ⊕ τ → ℚ⟦X⟧ := Sum.elim v (fun b ↦ w b+v a)
  have hshift : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (y i))
        (fun b ↦ rationalLift (future b))) := by
    apply independent_of_mem_adjoin hi
    let A := Algebra.adjoin E
      (Set.range (Sum.elim (fun i ↦ rationalLift (y i))
        (fun b ↦ rationalLift (future b))))
    have hm (z : ι ⊕ (κ ⊕ τ)) :
        Sum.elim (fun i ↦ rationalLift (y i))
          (fun b ↦ rationalLift (future b)) z ∈ A :=
      Algebra.subset_adjoin (Set.mem_range_self z)
    rintro (i|(i|b))
    · exact hm (.inl i)
    · exact hm (.inr (.inl i))
    · have hh := A.sub_mem (hm (.inr (.inr b))) (hm (.inr (.inl a)))
      simpa only [future,Sum.elim_inl,Sum.elim_inr,map_add,add_sub_cancel_right] using hh
  have hf (z : κ ⊕ τ) : First 1 (future z) 2 := by
    cases z with
    | inl i => exact hv i
    | inr b =>
      have hh := (First.of_half (hw b)).add (hv a)
      simpa only [future,Sum.elim_inr,zero_add] using hh
  have hn := first_replace_mixed x y future hx hy hf hshift
  apply independent_of_mem_adjoin hn
  let A := Algebra.adjoin E
    (Set.range (Sum.elim (fun i ↦ rationalLift (x i))
      (Sum.elim (fun i ↦ rationalLift (v i)) (fun b ↦ rationalLift (w b)))))
  have hm (z : ι ⊕ (κ ⊕ τ)) :
      Sum.elim (fun i ↦ rationalLift (x i))
        (Sum.elim (fun i ↦ rationalLift (v i)) (fun b ↦ rationalLift (w b))) z ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self z)
  rintro (i|(i|b))
  · exact hm (.inl i)
  · exact hm (.inr (.inl i))
  · change rationalLift (w b+v a) ∈ A
    rw [map_add]
    exact A.add_mem (hm (.inr (.inr b))) (hm (.inr (.inl a)))

end
end BinomialPowerSums.Coincident.SignedPrescribed
