import BinomialPowerSums.SignedPrescribedFirstStage

/-! # Individually prescribed positive alternating companion indices

First-index coordinates are recovered by the parabolic flow while
unused harmonic velocities are retained.  The higher indices are then
processed in increasing odd prime weight.  Each exponent may therefore
have any admissible positive index, with no common-index restriction.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open PowerSeries PrimeJet CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Independent reduced harmonic series recover one arbitrarily chosen
positive companion index at each exponent, simultaneously. -/
theorem variable_companions_of_reduced {ι : Type*} [Finite ι]
    (s j : ι → ℕ) (hs : ∀ i,2 ≤ s i) (hj : ∀ i,0 < j i)
    (hjs : ∀ i,j i < (s i+1)/2)
    (hb : AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (halfReduced (s i)))) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (HalfBlocks.row (s i) (j i))) := by
  classical
  let A : Set ι := {i | j i=1}
  let B := Aᶜ
  have hcoord : AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (coordinate (s i) (j i))) := by
    cases isEmpty_or_nonempty B with
    | inl h =>
      let : IsEmpty B := h
      have hj1 (i : ι) : j i=1 := by
        by_contra hn
        exact isEmptyElim (⟨i,hn⟩ : B)
      have hh := first_coordinates_of_reduced s
        (fun i ↦ by have := hjs i; rw [hj1 i] at this; omega) hb
      simpa only [hj1] using hh
    | inr h =>
      let : Nonempty B := h
      have hjB (i : B) : 2 ≤ j i.val := by
        have hne : j i.val≠1 := i.property
        have hpos := hj i.val
        omega
      have hxA (i : A) : First 1 (coordinate (s i.val) 1) (halfReduced (s i.val)) := by
        apply coordinate_first (s i.val) 1 (by have := hs i.val; omega) (by decide)
        have hi : j i.val=1 := i.property
        simpa only [hi] using hjs i.val
      have hred (i : ι) : First 1 (halfReduced (s i)) 2 := by
        have hh := First.of_half (half_reduced_first (s i))
        rw [show (C (2:ℚ) : ℚ⟦X⟧)=2 by norm_cast] at hh
        exact hh
      have hsum : AlgebraicIndependent (field seeds)
          (Sum.elim (fun i : A ↦ rationalLift (halfReduced (s i.val)))
            (fun i : B ↦ rationalLift (halfReduced (s i.val)))) := by
        convert hb.comp (Equiv.Set.sumCompl A) (Equiv.Set.sumCompl A).injective using 1
        funext z
        cases z <;> rfl
      have hfirst := first_replace_mixed
        (fun i : A ↦ coordinate (s i.val) 1)
        (fun i : A ↦ halfReduced (s i.val))
        (fun i : B ↦ halfReduced (s i.val))
        hxA (fun i ↦ hred i.val) (fun i ↦ hred i.val) hsum
      have hstart : AlgebraicIndependent (field seeds)
          (Sum.elim (fun i : B ↦ rationalLift (halfReduced (s i.val)))
            (fun i : A ↦ rationalLift (coordinate (s i.val) 1))) := by
        convert hfirst.comp (Equiv.sumComm B A) (Equiv.sumComm B A).injective using 1
        funext z
        cases z <;> rfl
      let D : ℕ → PartialPrimeFlow.Operation := fun k ↦
        halfOperation (2*(k+2)-1) (by omega)
      have hfinal : AlgebraicIndependent (field seeds)
          (Sum.elim (fun i : B ↦ rationalLift (coordinate (s i.val) (j i.val)))
            (fun i : A ↦ rationalLift (coordinate (s i.val) 1))) := by
        apply GradedPrimeFlow.graded_with_invariants D
          (fun k ↦ halfOperation_silent (2*(k+2)-1) (by omega))
          (fun i : B ↦ j i.val-2)
          (fun i : B ↦ coordinate (s i.val) (j i.val))
          (fun i : B ↦ halfReduced (s i.val))
          (fun i : A ↦ coordinate (s i.val) 1)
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
        · intro k i
          exact (hxA i).raise (by omega)
        · exact hstart
      let e : B ⊕ A ≃ ι := (Equiv.sumComm B A).trans (Equiv.Set.sumCompl A)
      apply (algebraicIndependent_equiv e).mp
      convert hfinal using 1
      funext z
      cases z with
      | inl i => rfl
      | inr i =>
        change rationalLift (coordinate (s i.val) (j i.val)) =
          rationalLift (coordinate (s i.val) 1)
        rw [i.property]
  apply independent_of_mem_adjoin hcoord
  intro i
  exact coordinate_mem _ (s i) (j i) (hs i) (hj i)
    (Algebra.subset_adjoin (Set.mem_range_self i))

/-- Every five prescribed alternating exponents may be assigned their
own admissible positive indices, simultaneously. -/
theorem actual_quintuple_variable_indices
    (e : Fin 5 → ℕ) (he : StrictMono e) (hmin : 4 ≤ e 0)
    (j : Fin 5 → ℕ) (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ series (alternatingCompanion (e i) (j i))) := by
  have hemin (i : Fin 5) : 4 ≤ e i := hmin.trans (he.monotone (Fin.zero_le i))
  have hm : StrictMono (fun i ↦ e i-1) := by
    intro i k hik
    have h := he hik
    have hi := hemin i
    change e i-1 < e k-1
    omega
  have hb : AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (halfReduced (e i-1))) :=
    OddDigitLaw.independent_of_linearIndependent _
      (fun i ↦ half_reduced_law (e i-1))
      (reduced_quintuple_independent (fun i ↦ e i-1) hm (by omega))
  have h := variable_companions_of_reduced (fun i ↦ e i-1) j
    (fun i ↦ by have := hemin i; omega) hj
    (fun i ↦ by
      simpa only [Nat.sub_add_cancel (by have := hemin i; omega : 1 ≤ e i)]
        using (hje i)) hb
  have hfamily : (fun i ↦ rationalLift (HalfBlocks.row (e i-1) (j i))) =
      (fun i ↦ series (alternatingCompanion (e i) (j i))) := by
    funext i
    simp only [HalfBlocks.row,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hemin i; omega : 1 ≤ e i)]
  rw [← hfamily]
  exact h

/-- For every finite cardinality there is one exponent cutoff which
works for every injective exponent family and every assignment of
admissible positive companion indices. -/
theorem uniform_actual_variable_indices (n : ℕ) :
    ∃ N : ℕ,∀ e : Fin n → ℕ,Function.Injective e → (∀ i,N ≤ e i) →
      ∀ j : Fin n → ℕ,(∀ i,0 < j i) → (∀ i,j i < e i/2) →
        AlgebraicIndependent (field seeds)
          (fun i ↦ series (alternatingCompanion (e i) (j i))) := by
  obtain ⟨N,hN⟩ := uniform_reduced_family n
  refine ⟨max (N+1) 4,fun e he hE j hj hje ↦ ?_⟩
  have hemin (i : Fin n) : 4 ≤ e i := (le_max_right _ _).trans (hE i)
  have hm : Function.Injective (fun i ↦ e i-1) := by
    intro i k hik
    apply he
    have hi := hemin i
    have hk := hemin k
    change e i-1=e k-1 at hik
    omega
  have hb := hN (fun i ↦ e i-1) hm (fun i ↦ by have := hE i; omega)
  have h := variable_companions_of_reduced (fun i ↦ e i-1) j
    (fun i ↦ by have := hemin i; omega) hj
    (fun i ↦ by
      simpa only [Nat.sub_add_cancel (by have := hemin i; omega : 1 ≤ e i)]
        using (hje i)) hb
  have hfamily : (fun i ↦ rationalLift (HalfBlocks.row (e i-1) (j i))) =
      (fun i ↦ series (alternatingCompanion (e i) (j i))) := by
    funext i
    simp only [HalfBlocks.row,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hemin i; omega : 1 ≤ e i)]
  rw [← hfamily]
  exact h

end
end BinomialPowerSums.Coincident.SignedPrescribed
