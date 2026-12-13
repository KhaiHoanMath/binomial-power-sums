import BinomialPowerSums.CoincidentMixedSignedVelocities
import BinomialPowerSums.CoincidentSignedIndependence

/-! # Signed companion flows over an invariant coefficient field -/
namespace BinomialPowerSums.Coincident.SignedHarmonicDigits
open PowerSeries PrimeJet CompanionJets HarmonicDigits WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem relative_half_silent {κ : Type*} (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, HalfBlocks.First (v i) 0) (k : ℕ) (hk : 0 < k) :
    (halfOperation k hk).Silent (SeedInvariantScalars.coefficientRing v) := by
  apply SeedInvariantScalars.silent v (halfOperation k hk) (halfOperation_silent k hk)
  intro i
  change First k (v i) 0
  have h := First.of_half (hv i)
  by_cases he : k=1
  · simpa only [he] using h
  · exact h.raise (by omega)

set_option backward.isDefEq.respectTransparency false in
theorem relative_higher_coordinates {κ ι : Type*} (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, HalfBlocks.First (v i) 0)
    (hvs : ∀ i, Supported HalfBlocks.m 0 (rationalLift (v i)))
    (j : ℕ) (hj : 2 ≤ j) (s : ι → ℕ) (hs : ∀ i, 1 ≤ s i)
    (hjs : ∀ i, j < (s i+1)/2)
    (hb : AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i ↦ rationalLift (halfAffine (s i)))) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i ↦ rationalLift (coordinate (s i) j)) := by
  have hbL := relative_reduced_independent v hvs s hb
  have hbP : AlgebraicIndependent (SeedInvariantScalars.coefficientRing v)
      (fun i ↦ liftQ (halfReduced (s i))) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom (SeedInvariantScalars.coefficientRing v) ℂ⟦X⟧ (LaurentSeries ℂ))
    exact SeedInvariantScalars.independent_over_ring v hbL
  have h := (halfOperation (2*j-1) (by omega)).linear_independent
    (SeedInvariantScalars.coefficientRing v) (relative_half_silent v hv (2*j-1) (by omega))
    (fun i ↦ coordinate (s i) j) (fun i ↦ halfReduced (s i))
    (fun i ↦ coordinate_first (s i) j (hs i) (by omega) (hjs i))
    (fun i ↦ reduced_invariant (s i) j hj) hbP
  have hL := h.map' (f := IsScalarTower.toAlgHom (SeedInvariantScalars.coefficientRing v)
    ℂ⟦X⟧ (LaurentSeries ℂ)) (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))
  exact SeedInvariantScalars.independent_over_field v hL

set_option backward.isDefEq.respectTransparency false in
theorem relative_first_coordinates {κ ι : Type*} (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, HalfBlocks.First (v i) 0) (s : ι → ℕ) (hs : ∀ i, 3 ≤ s i)
    (hb : AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun i ↦ rationalLift (halfAffine (s i)))) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField v)
      (fun o ↦ rationalLift (firstCoordinates s o)) := by
  have hbP : AlgebraicIndependent (SeedInvariantScalars.coefficientRing v)
      (fun i ↦ liftQ (halfAffine (s i))) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom (SeedInvariantScalars.coefficientRing v) ℂ⟦X⟧ (LaurentSeries ℂ))
    exact SeedInvariantScalars.independent_over_ring v hb
  have hx : First 1 (coordinate 3 1) (halfReduced 3) :=
    coordinate_first 3 1 (by decide) (by decide) (by decide)
  have ha : First 1 (halfReduced 3) 2 := by
    have h := First.of_half (half_reduced_first 3)
    rw [show (C (2:ℚ) : ℚ⟦X⟧)=2 by norm_cast] at h
    exact h
  have h₁ : First 1 1 0 := by
    simpa using First.rational_constant (by decide : 0 < 1) 1
  have h := (halfOperation 1 (by decide)).parabolic_independent
    (SeedInvariantScalars.coefficientRing v) (relative_half_silent v hv 1 (by decide))
    (coordinate 3 1) (halfReduced 3) (fun i ↦ affineCoordinate (s i))
    (fun i ↦ halfAffine (s i)) hx ha h₁
    (fun i ↦ affine_coordinate_first (s i) (hs i)) (fun i ↦ affine_invariant (s i)) hbP
  have hL := h.map' (f := IsScalarTower.toAlgHom (SeedInvariantScalars.coefficientRing v)
    ℂ⟦X⟧ (LaurentSeries ℂ)) (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))
  apply SeedInvariantScalars.independent_over_field v
  convert hL using 1
  funext o
  cases o <;> rfl

end
end BinomialPowerSums.Coincident.SignedHarmonicDigits
