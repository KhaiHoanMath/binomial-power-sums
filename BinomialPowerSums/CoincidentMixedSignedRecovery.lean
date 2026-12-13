import BinomialPowerSums.CoincidentMixedSignedFlows
import BinomialPowerSums.CoincidentSignedRecovery

/-! # Relative recovery of the actual signed companions -/
namespace BinomialPowerSums.Coincident.SignedHarmonicDigits
open PowerSeries PrimeJet CompanionJets HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem relative_finite_higher {κ ι : Type*} [Finite ι] (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, HalfBlocks.First (v i) 0)
    (hvs : ∀ i, Supported HalfBlocks.m 0 (rationalLift (v i)))
    (j : ℕ) (hj : 2 ≤ j) (s : ι → ℕ) (hs : ∀ i, 2 ≤ s i)
    (hjs : ∀ i, j < (s i+1)/2)
    (hb : AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i ↦ rationalLift (halfAffine (s i)))) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i ↦ rationalLift (HalfBlocks.row (s i) j)) := by
  apply independent_of_mem_adjoin (relative_higher_coordinates v hv hvs j hj s
    (fun i ↦ by have := hs i; omega) hjs hb)
  let A := Algebra.adjoin (SeedInvariantScalars.extendedField v)
    (Set.range fun i ↦ rationalLift (HalfBlocks.row (s i) j))
  intro i
  have hu : rationalLift (HalfBlocks.row (s i) j) ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self i)
  exact coordinate_mem (A.restrictScalars (field seeds)) (s i) j (hs i) (by omega)
    hu

theorem relative_finite_first {κ ι : Type*} [Finite ι] (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, HalfBlocks.First (v i) 0) (s : ι → ℕ) (hs : ∀ i, 3 ≤ s i)
    (hb : AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i ↦ rationalLift (halfAffine (s i)))) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField v) (firstFamily s) := by
  apply independent_of_mem_adjoin (relative_first_coordinates v hv s hs hb)
  let A := Algebra.adjoin (SeedInvariantScalars.extendedField v) (Set.range (firstFamily s))
  have hu (o : Option ι) : firstFamily s o ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self o)
  have h₃ : rationalLift (coordinate 3 1) ∈ A :=
    coordinate_mem (A.restrictScalars (field seeds)) 3 1 (by decide) (by decide) (hu none)
  intro o
  cases o with
  | none => exact h₃
  | some i =>
    change rationalLift (affineCoordinate (s i)) ∈ A
    rw [affineCoordinate,map_sub]
    exact A.sub_mem (coordinate_mem (A.restrictScalars (field seeds)) (s i) 1
      (by have := hs i; omega) (by decide) (hu (some i))) h₃

/-- Relative recovery works for infinitely many actual companion rows.
The ordinary-stage theorem discharges the invariant-independence input. -/
theorem relative_companions {κ ι : Type*} (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, HalfBlocks.First (v i) 0)
    (hvs : ∀ i, Supported HalfBlocks.m 0 (rationalLift (v i)))
    (j : ℕ) (hj : 0 < j) (s : ι → ℕ) (hs : ∀ i, 2 ≤ s i)
    (hjs : ∀ i, j < (s i+1)/2)
    (hb : AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i ↦ rationalLift (halfAffine (s i)))) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i ↦ rationalLift (HalfBlocks.row (s i) j)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let : Fintype t := ht.fintype
  have hb' := hb.comp (fun i : t ↦ i.val) Subtype.val_injective
  by_cases hj1 : j=1
  · subst j
    have h := relative_finite_first v hv (fun i : t ↦ s i.val)
      (fun i ↦ by have := hjs i.val; omega) hb'
    exact h.comp some (Option.some_injective _)
  · exact relative_finite_higher v hv hvs j (by omega) (fun i : t ↦ s i.val)
      (fun i ↦ hs i.val) (fun i ↦ hjs i.val) hb'

end
end BinomialPowerSums.Coincident.SignedHarmonicDigits
