import BinomialPowerSums.GradedPrimeFlow
import BinomialPowerSums.SignedPrescribedQuintic

/-! # Prescribed signed companions with individually chosen higher indices

Each exponent may be assigned its own admissible companion index at
least two.  The exact theorem retains five arbitrary prescribed
exponents.  At each finite cardinality the uniform theorem has one
cutoff independent of the entire index assignment.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open PowerSeries PrimeJet CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Independent actual odd harmonic velocities recover companions at
different higher indices in the same family. -/
theorem variable_higher_companions_of_reduced {ι : Type*} [Finite ι]
    (s j : ι → ℕ) (hs : ∀ i,2 ≤ s i) (hj : ∀ i,2 ≤ j i)
    (hjs : ∀ i,j i < (s i+1)/2)
    (hb : AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (halfReduced (s i)))) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (HalfBlocks.row (s i) (j i))) := by
  let D : ℕ → PartialPrimeFlow.Operation := fun k ↦
    halfOperation (2*(k+2)-1) (by omega)
  have hcoord : AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (coordinate (s i) (j i))) := by
    apply GradedPrimeFlow.graded D
      (fun k ↦ halfOperation_silent (2*(k+2)-1) (by omega))
      (fun i ↦ j i-2) (fun i ↦ coordinate (s i) (j i))
      (fun i ↦ halfReduced (s i))
    · intro i
      change First (2*(j i-2+2)-1) (coordinate (s i) (j i)) (halfReduced (s i))
      rw [Nat.sub_add_cancel (hj i)]
      exact coordinate_first (s i) (j i) (by have := hs i; omega)
        (by have := hj i; omega) (hjs i)
    · intro k i hik
      change First (2*(k+2)-1) (coordinate (s i) (j i)) 0
      exact (coordinate_first (s i) (j i) (by have := hs i; omega)
        (by have := hj i; omega) (hjs i)).raise (by have := hj i; omega)
    · intro k i
      exact reduced_invariant (s i) (k+2) (by omega)
    · exact hb
  apply independent_of_mem_adjoin hcoord
  intro i
  exact coordinate_mem _ (s i) (j i) (hs i) (by have := hj i; omega)
    (Algebra.subset_adjoin (Set.mem_range_self i))

/-- Five prescribed signed exponents, each with its own admissible
index at least two, are jointly independent over all seed derivatives. -/
theorem actual_quintuple_variable_higher_indices
    (e : Fin 5 → ℕ) (he : StrictMono e) (hmin : 4 ≤ e 0)
    (j : Fin 5 → ℕ) (hj : ∀ i,2 ≤ j i) (hje : ∀ i,j i < e i/2) :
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
  have h := variable_higher_companions_of_reduced (fun i ↦ e i-1) j
    (fun i ↦ by have := hemin i; omega) hj
    (fun i ↦ by simpa only [Nat.sub_add_cancel (by have := hemin i; omega : 1 ≤ e i)]
      using hje i) hb
  have hfamily : (fun i ↦ rationalLift (HalfBlocks.row (e i-1) (j i))) =
      (fun i ↦ series (alternatingCompanion (e i) (j i))) := by
    funext i
    simp only [HalfBlocks.row,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hemin i; omega : 1 ≤ e i)]
  rw [← hfamily]
  exact h

/-- The velocities themselves satisfy the all-cardinality uniform
property used by the graded recovery theorem. -/
theorem uniform_reduced_family (n : ℕ) :
    ∃ N : ℕ,∀ s : Fin n → ℕ,Function.Injective s → (∀ i,N ≤ s i) →
      AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (halfReduced (s i))) := by
  obtain ⟨N,hN⟩ := uniform_differences n 3
  refine ⟨N,fun s hs hS ↦ ?_⟩
  apply half_reduced_independent s
  simpa only [differences,halfAffine] using hN s hs hS

/-- One cutoff depends only on the finite cardinality.  All distinct
exponents above it may be assigned arbitrary admissible indices at
least two, simultaneously; no common-index hypothesis remains. -/
theorem uniform_actual_variable_higher_indices (n : ℕ) :
    ∃ N : ℕ,∀ e : Fin n → ℕ,Function.Injective e → (∀ i,N ≤ e i) →
      ∀ j : Fin n → ℕ,(∀ i,2 ≤ j i) → (∀ i,j i < e i/2) →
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
  have h := variable_higher_companions_of_reduced (fun i ↦ e i-1) j
    (fun i ↦ by have := hemin i; omega) hj
    (fun i ↦ by simpa only [Nat.sub_add_cancel (by have := hemin i; omega : 1 ≤ e i)]
      using hje i) hb
  have hfamily : (fun i ↦ rationalLift (HalfBlocks.row (e i-1) (j i))) =
      (fun i ↦ series (alternatingCompanion (e i) (j i))) := by
    funext i
    simp only [HalfBlocks.row,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hemin i; omega : 1 ≤ e i)]
  rw [← hfamily]
  exact h

end
end BinomialPowerSums.Coincident.SignedPrescribed
