import BinomialPowerSums.CoincidentCrossConstants
import BinomialPowerSums.SeedInvariantScalars

/-! # The missing signed reference velocity over an ordinary-row field

The normalized odd reference has a first pole at half a prime. Ordinary
companions and the affine odd differences have no such pole, so the
reference remains transcendental after both families are adjoined.
-/
namespace BinomialPowerSums.Coincident.SignedHarmonicDigits
open PowerSeries PrimeJet SharedPrime CompanionJets HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem odd_index_zero : OddDigitLaw.index 0 = HalfBlocks.m := by
  funext p
  simp only [OddDigitLaw.index, zero_mul, zero_add, HalfBlocks.m]

theorem reference_transcendental {κ ι : Type*} (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, Supported HalfBlocks.m 0 (rationalLift (v i))) (s : ι → ℕ) :
    Transcendental (Algebra.adjoin (SeedInvariantScalars.extendedField v)
      (Set.range fun i ↦ rationalLift (halfAffine (s i)))) (rationalLift (halfReduced 3)) := by
  let S : Set (LaurentSeries ℂ) := seeds ∪ Set.range (fun i ↦ rationalLift (v i))
  let T : Set (LaurentSeries ℂ) := Set.range (fun i ↦ rationalLift (halfAffine (s i)))
  have hj : Jump HalfBlocks.m 0 (halfReduced 3) := by
    have h := (half_reduced_law 3).jump 0 (fun _ hi ↦ False.elim (by omega))
      (show coeff 0 (halfReduced 3) ≠ 0 by
        rw [coeff_zero_eq_constantCoeff_apply,half_reduced_zero]; norm_num)
    rwa [odd_index_zero] at h
  have ht : Filter.Tendsto HalfBlocks.m Filter.atTop Filter.atTop := by
    rw [← odd_index_zero]
    exact OddDigitLaw.index_tendsto 0
  have htr : Transcendental (field (S ∪ T)) (rationalLift (halfReduced 3)) := by
    apply hj.over_field ht
    rintro z ((hz | ⟨i,rfl⟩) | ⟨i,rfl⟩)
    · exact seeds_uniform _ _ z hz
    · exact hv i
    · have h := (half_affine_law (s i)).supported_before 1 0 (by decide)
        (fun n hn ↦ by
          have he : n=0 := by omega
          rw [he,coeff_zero_eq_constantCoeff_apply,half_affine_zero])
      rw [odd_index_zero] at h
      exact h
  apply transfer htr
  intro b
  have hmem : ∀ z ∈ Algebra.adjoin (SeedInvariantScalars.extendedField v) T,
      z ∈ field (S ∪ T) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact IntermediateField.subset_adjoin _ _ (.inr hz)
    | algebraMap z =>
      have hz : z.val ∈ field S := by
        change z.val ∈ field (seeds ∪ Set.range fun i ↦ (liftQ (v i) : LaurentSeries ℂ))
        rw [← SeedInvariantScalars.union_field]
        exact z.property
      exact (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left) hz
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  exact isAlgebraic_algebraMap (A := LaurentSeries ℂ)
    (⟨b.val,hmem b.val b.property⟩ : field (S ∪ T))

theorem finite_relative_reduced_independent {κ ι : Type*} [Finite ι]
    (v : κ → ℚ⟦X⟧) (hv : ∀ i, Supported HalfBlocks.m 0 (rationalLift (v i)))
    (s : ι → ℕ)
    (hb : AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i ↦ rationalLift (halfAffine (s i)))) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i ↦ rationalLift (halfReduced (s i))) := by
  have h := (hb.option_iff_transcendental (rationalLift (halfReduced 3))).mpr
    (reference_transcendental v hv s)
  let z : Option ι → LaurentSeries ℂ := fun o ↦ o.elim (rationalLift (halfReduced 3))
    (fun i ↦ rationalLift (halfReduced (s i)))
  have hz : AlgebraicIndependent (SeedInvariantScalars.extendedField v) z := by
    apply independent_of_mem_adjoin h
    let A := Algebra.adjoin (SeedInvariantScalars.extendedField v) (Set.range z)
    have hm (o : Option ι) : z o ∈ A := Algebra.subset_adjoin (Set.mem_range_self o)
    intro o
    cases o with
    | none => exact hm none
    | some i =>
      change rationalLift (halfAffine (s i)) ∈ A
      rw [halfAffine,map_sub]
      exact A.sub_mem (hm (some i)) (hm none)
  exact hz.comp some (Option.some_injective _)

theorem relative_reduced_independent {κ ι : Type*}
    (v : κ → ℚ⟦X⟧) (hv : ∀ i, Supported HalfBlocks.m 0 (rationalLift (v i)))
    (s : ι → ℕ)
    (hb : AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i ↦ rationalLift (halfAffine (s i)))) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i ↦ rationalLift (halfReduced (s i))) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let : Fintype t := ht.fintype
  exact finite_relative_reduced_independent v hv (fun i : t ↦ s i.val)
    (hb.comp (fun i : t ↦ i.val) Subtype.val_injective)

end
end BinomialPowerSums.Coincident.SignedHarmonicDigits
