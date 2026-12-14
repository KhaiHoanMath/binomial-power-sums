import BinomialPowerSums.SignedVariableInvariantStage

/-! # Individually prescribed alternating rows retaining invariants

The first parabolic stage and the higher graded stages preserve every
member of a supplied half-prime invariant family. In particular the
ordinary companions may have arbitrary, independently chosen indices.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open PowerSeries PrimeJet CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Recover one individually prescribed positive alternating companion
at each parameter, retaining an arbitrary independent invariant family. -/
theorem variable_companions_with_invariants {ι κ : Type*} [Finite ι] [Finite κ]
    (s j : ι → ℕ) (hs : ∀ i,2 ≤ s i) (hj : ∀ i,0 < j i)
    (hjs : ∀ i,j i < (s i+1)/2)
    (w : κ → ℚ⟦X⟧) (hw : ∀ a,HalfBlocks.First (w a) 0)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (halfReduced (s i)))
        (fun a ↦ rationalLift (w a)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (s i) (j i)))
        (fun a ↦ rationalLift (w a))) := by
  classical
  let A : Set ι := {i | j i=1}
  let B := Aᶜ
  have hcoord : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (coordinate (s i) (j i)))
        (fun a ↦ rationalLift (w a))) := by
    cases isEmpty_or_nonempty B with
    | inl h =>
      let : IsEmpty B := h
      have hj1 (i : ι) : j i=1 := by
        by_contra hn
        exact isEmptyElim (⟨i,hn⟩ : B)
      have hh := first_coordinates_with_invariants s
        (fun i ↦ by have := hjs i; rw [hj1 i] at this; omega) w hw hi
      simpa only [hj1] using hh
    | inr h =>
      let : Nonempty B := h
      have hjB (i : B) : 2 ≤ j i.val := by
        have hne : j i.val≠1 := i.property
        have hp := hj i.val
        omega
      have hxA (i : A) : First 1 (coordinate (s i.val) 1) (halfReduced (s i.val)) := by
        apply coordinate_first (s i.val) 1 (by have := hs i.val; omega) (by decide)
        have hh : j i.val=1 := i.property
        simpa only [hh] using hjs i.val
      have hred (i : ι) : First 1 (halfReduced (s i)) 2 := by
        have hh := First.of_half (half_reduced_first (s i))
        rw [show (C (2:ℚ) : ℚ⟦X⟧)=2 by norm_cast] at hh
        exact hh
      let e : A ⊕ (B ⊕ κ) ≃ ι ⊕ κ :=
        (Equiv.sumAssoc A B κ).symm.trans
          (Equiv.sumCongr (Equiv.Set.sumCompl A) (Equiv.refl κ))
      have hsum : AlgebraicIndependent (field seeds)
          (Sum.elim (fun i : A ↦ rationalLift (halfReduced (s i.val)))
            (Sum.elim (fun i : B ↦ rationalLift (halfReduced (s i.val)))
              (fun a ↦ rationalLift (w a)))) := by
        convert hi.comp e e.injective using 1
        funext z
        rcases z with i|(i|a) <;> rfl
      have hfirst := first_replace_mixed_with_invariants
        (fun i : A ↦ coordinate (s i.val) 1)
        (fun i : A ↦ halfReduced (s i.val))
        (fun i : B ↦ halfReduced (s i.val)) w
        hxA (fun i ↦ hred i.val) (fun i ↦ hred i.val) hw hsum
      let fixed : A ⊕ κ → ℚ⟦X⟧ := Sum.elim (fun i ↦ coordinate (s i.val) 1) w
      let q : B ⊕ (A ⊕ κ) → A ⊕ (B ⊕ κ) :=
        Sum.elim (fun i ↦ .inr (.inl i))
          (Sum.elim Sum.inl (fun a ↦ .inr (.inr a)))
      have hq : Function.Injective q := by
        rintro (i|(i'|a)) (k|(k'|b)) hh <;> simp_all [q]
      have hstart : AlgebraicIndependent (field seeds)
          (Sum.elim (fun i : B ↦ rationalLift (halfReduced (s i.val)))
            (fun a ↦ rationalLift (fixed a))) := by
        convert hfirst.comp q hq using 1
        funext z
        rcases z with i|(i|a) <;> rfl
      let D : ℕ → PartialPrimeFlow.Operation := fun k ↦
        halfOperation (2*(k+2)-1) (by omega)
      have hfinal : AlgebraicIndependent (field seeds)
          (Sum.elim (fun i : B ↦ rationalLift (coordinate (s i.val) (j i.val)))
            (fun a ↦ rationalLift (fixed a))) := by
        apply GradedPrimeFlow.graded_with_invariants D
          (fun k ↦ halfOperation_silent (2*(k+2)-1) (by omega))
          (fun i : B ↦ j i.val-2)
          (fun i : B ↦ coordinate (s i.val) (j i.val))
          (fun i : B ↦ halfReduced (s i.val)) fixed
        · intro i
          change First (2*(j i.val-2+2)-1)
            (coordinate (s i.val) (j i.val)) (halfReduced (s i.val))
          rw [Nat.sub_add_cancel (hjB i)]
          exact coordinate_first (s i.val) (j i.val)
            (by have := hs i.val; omega) (hj i.val) (hjs i.val)
        · intro k i hik
          exact (coordinate_first (s i.val) (j i.val)
            (by have := hs i.val; omega) (hj i.val) (hjs i.val)).raise
            (by have := hjB i; omega)
        · intro k i
          exact reduced_invariant (s i.val) (k+2) (by omega)
        · intro k a
          cases a with
          | inl i => exact (hxA i).raise (by omega)
          | inr a => exact (First.of_half (hw a)).raise (by omega)
        · exact hstart
      let e' : B ⊕ (A ⊕ κ) ≃ ι ⊕ κ :=
        (Equiv.sumAssoc B A κ).symm.trans
          (Equiv.sumCongr ((Equiv.sumComm B A).trans (Equiv.Set.sumCompl A))
            (Equiv.refl κ))
      apply (algebraicIndependent_equiv e').mp
      convert hfinal using 1
      funext z
      rcases z with i|(i|a)
      · rfl
      · change rationalLift (coordinate (s i.val) (j i.val)) =
          rationalLift (coordinate (s i.val) 1)
        rw [i.property]
      · rfl
  apply independent_of_mem_adjoin hcoord
  let C := Algebra.adjoin (field seeds)
    (Set.range (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (s i) (j i)))
      (fun a ↦ rationalLift (w a))))
  have hm (z : ι ⊕ κ) : Sum.elim
      (fun i ↦ rationalLift (HalfBlocks.row (s i) (j i)))
      (fun a ↦ rationalLift (w a)) z ∈ C :=
    Algebra.subset_adjoin (Set.mem_range_self z)
  rintro (i|a)
  · exact coordinate_mem C (s i) (j i) (hs i) (hj i) (hm (.inl i))
  · exact hm (.inr a)

end
end BinomialPowerSums.Coincident.SignedPrescribed
