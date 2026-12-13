import BinomialPowerSums.CoincidentDigitIndependence
import BinomialPowerSums.CoincidentParabolicCoordinates
import BinomialPowerSums.FullPrimeSeedRing
import BinomialPowerSums.FullPrimeParabolic

/-! # An arbitrary family of affine harmonic invariants and companion coordinates

The same parabolic prime flow acts on every ordinary exponent. Its invariant
velocities are affine second differences of the actual normalized harmonic
corrections, rather than additional formal indeterminates.
-/
namespace BinomialPowerSums.Coincident.HarmonicDigits
open PowerSeries PrimeJet SharedPrime FullPrimeBlocks OrdinaryBlocks CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- The affine second difference relative to the exponents three and four. -/
def affineHarmonic (r : ℕ) : ℚ⟦X⟧ :=
  normalized r - C ((r:ℚ)-3)*normalized 4 + C ((r:ℚ)-4)*normalized 3

/-- The corresponding actual first-companion coordinate. -/
def affineCompanion (r : ℕ) : ℚ⟦X⟧ :=
  Y (r-1) - C ((r:ℚ)-3)*x

theorem affineHarmonic_law (r : ℕ) (hr : 0 < r) :
    EventualDigitLaw (affineHarmonic r) := by
  have h := ((normalized_digitLaw r hr).eventual.sub
    ((normalized_digitLaw 4 (by decide)).eventual.smul ((r:ℚ)-3))).add
    ((normalized_digitLaw 3 (by decide)).eventual.smul ((r:ℚ)-4))
  simpa only [PowerSeries.smul_eq_C_mul,affineHarmonic] using h

theorem affineHarmonic_zero (r : ℕ) : coeff 0 (affineHarmonic r) = 0 := by
  simp [affineHarmonic]

theorem affineHarmonic_one (r : ℕ) : coeff 1 (affineHarmonic r) = 0 := by
  rw [affineHarmonic,map_add,map_sub,coeff_C_mul,coeff_C_mul,
    normalized_one,normalized_one,normalized_one]
  norm_num
  ring

private theorem first_sub_family {f g u v : ℚ⟦X⟧}
    (hf : First f u) (hg : First g v) : First (f-g) (u-v) := by
  have h := hf.add ((First.rational_constant (-1)).mul hg)
  simpa only [map_neg,map_one,neg_one_mul,zero_mul,zero_add,sub_eq_add_neg] using h

theorem normalized_first_at (r : ℕ) (hr : 0 < r) :
    First (normalized r) (C (r:ℚ)) := by
  obtain ⟨s,rfl⟩ : ∃ s, r=s+1 := ⟨r-1,by omega⟩
  simpa only [Nat.cast_add,Nat.cast_one] using normalized_first s

theorem affineHarmonic_first (r : ℕ) (hr : 0 < r) :
    First (affineHarmonic r) 0 := by
  have h := (first_sub_family (normalized_first_at r hr)
    ((First.rational_constant ((r:ℚ)-3)).mul (normalized_first_at 4 (by decide)))).add
    ((First.rational_constant ((r:ℚ)-4)).mul (normalized_first_at 3 (by decide)))
  convert h using 1
  · rfl
  · simp only [zero_mul,zero_add,map_sub,map_natCast,map_ofNat]
    ring

theorem affineCompanion_first (r : ℕ) (hr : 5 ≤ r) :
    First (affineCompanion r) (affineHarmonic r) := by
  have hy : First (Y (r-1)) (normalized r-normalized 3) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using Y_first (r-1) (by omega)
  have h := first_sub_family hy
    ((First.rational_constant ((r:ℚ)-3)).mul x_first)
  convert h using 1
  · rfl
  · simp only [affineHarmonic,a,zero_mul,zero_add,map_sub,map_natCast,map_ofNat]
    ring

set_option backward.isDefEq.respectTransparency false in
/-- Any linearly independent selection of the actual invariant velocities
gives an algebraically independent family of actual parabolic coordinates,
over all derivatives of all seeds. The selection may be infinite. -/
theorem affine_coordinates_independent {ι : Type*} (r : ι → ℕ)
    (hr : ∀ i, 5 ≤ r i)
    (hlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i))) :
    AlgebraicIndependent (field seeds)
      (fun o : Option ι ↦ o.elim (rationalLift x)
        (fun i ↦ rationalLift (affineCompanion (r i)))) := by
  let : Algebra seedCoefficientRing (LaurentSeries ℂ) := seedLaurentAlgebra
  let : IsScalarTower seedCoefficientRing ℂ⟦X⟧ (LaurentSeries ℂ) := seedLaurentTower
  have hbL := digit_independent_of_linearIndependent
    (fun i ↦ affineHarmonic (r i)) (fun i ↦ affineHarmonic_law _ (by have := hr i; omega)) hlin
  have hb : AlgebraicIndependent seedCoefficientRing
      (fun i ↦ liftQ (affineHarmonic (r i))) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom seedCoefficientRing ℂ⟦X⟧ (LaurentSeries ℂ))
    exact independent_over_seed_ring hbL
  have h := parabolic_independent seedCoefficientRing seedCoefficientRing_le x a
    (fun i ↦ affineCompanion (r i)) (fun i ↦ affineHarmonic (r i)) x_first a_first
    (fun i ↦ affineCompanion_first _ (hr i))
    (fun i ↦ affineHarmonic_first _ (by have := hr i; omega)) hb
  have hL := h.map' (f := IsScalarTower.toAlgHom seedCoefficientRing ℂ⟦X⟧ (LaurentSeries ℂ))
    (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))
  have hK := independent_over_seed_field hL
  convert hK using 1
  funext o
  cases o <;> rfl

end
end BinomialPowerSums.Coincident.HarmonicDigits
