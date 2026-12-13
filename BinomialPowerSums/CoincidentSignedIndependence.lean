import BinomialPowerSums.CoincidentSignedCoordinates
import BinomialPowerSums.PartialPrimeParabolic
import BinomialPowerSums.FullPrimeSeedRing

/-! # Independent alternating flows at every positive index -/
namespace BinomialPowerSums.Coincident.SignedHarmonicDigits
open PowerSeries PrimeJet CompanionJets HarmonicDigits WeightedHalfPrimeBlocks
open FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

def halfOperation (k : ℕ) (hk : 0 < k) : PartialPrimeFlow.Operation where
  graph := WeightedHalfPrimeBlocks.First k
  zero := First.const hk (zero_mem _)
  add := First.add
  mul := First.mul
  zero_image := First.zero

theorem halfOperation_silent (k : ℕ) (hk : 0 < k) :
    (halfOperation k hk).Silent seedCoefficientRing := by
  intro c hc φ
  exact First.const hk (project_mem (seedCoefficientRing_le hc) φ)

set_option backward.isDefEq.respectTransparency false in
theorem higher_coordinates_independent {ι : Type*} (j : ℕ) (hj : 2 ≤ j)
    (s : ι → ℕ) (hs : ∀ i, 1 ≤ s i) (hjs : ∀ i, j < (s i+1)/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfAffine (s i))) :
    AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (coordinate (s i) j)) := by
  have hbL := half_reduced_independent s hlin
  have hb : AlgebraicIndependent seedCoefficientRing (fun i ↦ liftQ (halfReduced (s i))) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom seedCoefficientRing ℂ⟦X⟧ (LaurentSeries ℂ))
    exact independent_over_seed_ring hbL
  have h := (halfOperation (2*j-1) (by omega)).linear_independent seedCoefficientRing
    (halfOperation_silent (2*j-1) (by omega))
    (fun i ↦ coordinate (s i) j) (fun i ↦ halfReduced (s i))
    (fun i ↦ coordinate_first (s i) j (hs i) (by omega) (hjs i))
    (fun i ↦ reduced_invariant (s i) j hj) hb
  have hL := h.map' (f := IsScalarTower.toAlgHom seedCoefficientRing ℂ⟦X⟧ (LaurentSeries ℂ))
    (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))
  exact independent_over_seed_field hL

def firstCoordinates {ι : Type*} (s : ι → ℕ) : Option ι → ℚ⟦X⟧ :=
  fun o ↦ o.elim (coordinate 3 1) (fun i ↦ affineCoordinate (s i))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem first_coordinates_independent {ι : Type*} (s : ι → ℕ) (hs : ∀ i, 3 ≤ s i)
    (hlin : LinearIndependent ℚ (fun i ↦ halfAffine (s i))) :
    AlgebraicIndependent (field seeds) (fun o ↦ rationalLift (firstCoordinates s o)) := by
  have hbL := half_affine_independent s hlin
  have hb : AlgebraicIndependent seedCoefficientRing (fun i ↦ liftQ (halfAffine (s i))) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom seedCoefficientRing ℂ⟦X⟧ (LaurentSeries ℂ))
    exact independent_over_seed_ring hbL
  have hx : First 1 (coordinate 3 1) (halfReduced 3) :=
    coordinate_first 3 1 (by decide) (by decide) (by decide)
  have ha : First 1 (halfReduced 3) 2 := by
    have h := First.of_half (half_reduced_first 3)
    rw [show (C (2:ℚ) : ℚ⟦X⟧)=2 by norm_cast] at h
    exact h
  have h₁ : First 1 1 0 := by
    simpa using First.rational_constant (by decide : 0 < 1) 1
  have h := (halfOperation 1 (by decide)).parabolic_independent seedCoefficientRing
    (halfOperation_silent 1 (by decide)) (coordinate 3 1) (halfReduced 3)
    (fun i ↦ affineCoordinate (s i)) (fun i ↦ halfAffine (s i)) hx ha h₁
    (fun i ↦ affine_coordinate_first (s i) (hs i)) (fun i ↦ affine_invariant (s i)) hb
  have hL := h.map' (f := IsScalarTower.toAlgHom seedCoefficientRing ℂ⟦X⟧ (LaurentSeries ℂ))
    (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))
  apply independent_over_seed_field
  convert hL using 1
  funext o
  cases o <;> rfl

end
end BinomialPowerSums.Coincident.SignedHarmonicDigits
