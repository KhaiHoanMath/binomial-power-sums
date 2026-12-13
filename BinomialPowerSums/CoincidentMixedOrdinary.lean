import BinomialPowerSums.CoincidentFieldRecovery
import BinomialPowerSums.CoincidentMixedDigitIndependence
import BinomialPowerSums.CoincidentCrossConstants
import BinomialPowerSums.SeedInvariantScalars
import BinomialPowerSums.PartialPrimeUnitParabolic

/-! # Ordinary companions over the field of signed harmonic invariants

The two prime-digit locations separate the actual harmonic velocities.
Signed affine invariants are constants for every weighted full-prime
operation, so they may be adjoined to its coefficient field. Recovery
then gives the original ordinary companions at every positive index.
-/

namespace BinomialPowerSums.Coincident.MixedOrdinary
open PowerSeries Filter PrimeJet SharedPrime CompanionJets Companions HarmonicDigits
open HigherIndex SignedHarmonicDigits SeedInvariantScalars
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R := RatFunc ℂ) (S := field seeds) (A := LaurentSeries ℂ) fun _ => rfl

variable {ι κ : Type*} (r : ι → ℕ) (t : κ → ℕ)

/-- Actual odd affine invariants used as coefficient-field generators. -/
def invariants : κ → ℚ⟦X⟧ := fun i => halfAffine (t i)

/-- Every seed derivative and the chosen odd affine harmonic corrections. -/
def generators : Set (LaurentSeries ℂ) :=
  seeds ∪ Set.range (fun i => rationalLift (invariants t i))

private theorem velocity_law (hr : ∀ i, 5 ≤ r i) (o : Option ι) :
    EventualDigitLaw (velocities r o) := by
  cases o with
  | none =>
    exact ((normalized_digitLaw 4 (by decide)).sub
      (normalized_digitLaw 3 (by decide))).eventual
  | some i => exact affineHarmonic_law _ (by have := hr i; omega)

/-- Joint independence of the actual harmonic systems follows from their
distinct prime-digit locations. -/
theorem velocities_over_invariants (hr : ∀ i, 5 ≤ r i)
    (hrlin : LinearIndependent ℚ (fun i => affineHarmonic (r i)))
    (htlin : LinearIndependent ℚ (fun i => halfAffine (t i))) :
    AlgebraicIndependent (extendedField (invariants t))
      (fun o => rationalLift (velocities r o)) := by
  apply independent_of_joint
  exact MixedDigits.independent_of_linearIndependent (velocities r) (invariants t)
    (velocity_law r hr) (fun i => half_affine_law (t i))
    (velocities_linearIndependent r hrlin) htlin

private theorem silent_invariants (k : ℕ) (hk : 0 < k) :
    (operation k hk).Silent (SeedInvariantScalars.coefficientRing (invariants t)) := by
  apply SeedInvariantScalars.silent _ _ (operation_silent k hk)
  intro i
  apply CrossConstants.odd_weighted_full_constant (half_affine_law (t i)) _ k hk
  simpa only [coeff_zero_eq_constantCoeff_apply] using half_affine_zero (t i)

private theorem first_coordinates (hr : ∀ i, 5 ≤ r i)
    (hrlin : LinearIndependent ℚ (fun i => affineHarmonic (r i)))
    (htlin : LinearIndependent ℚ (fun i => halfAffine (t i))) :
    AlgebraicIndependent (extendedField (invariants t))
      (fun o => rationalLift (coordinates 1 r o)) := by
  let v := invariants t
  let S := SeedInvariantScalars.coefficientRing v
  let D := operation 1 (by decide)
  have hbL : AlgebraicIndependent (extendedField v)
      (fun i => rationalLift (affineHarmonic (r i))) :=
    (velocities_over_invariants r t hr hrlin htlin).comp Option.some (Option.some_injective _)
  have hb : AlgebraicIndependent S (fun i => liftQ (affineHarmonic (r i))) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom S ℂ⟦X⟧ (LaurentSeries ℂ))
    exact independent_over_ring v hbL
  have hx : D.graph (coordinate 1 3) a := by
    change WeightedPrimeBlocks.First 1 (coordinate 1 3)
      (HarmonicDigits.normalized 4-HarmonicDigits.normalized 3)
    exact coordinate_first 1 3 (by decide) (by decide)
  have ha : D.graph a 1 := WeightedPrimeBlocks.First.of_full a_first
  have hh : D.graph (C (1/2)) 0 := WeightedPrimeBlocks.First.rational_constant (by decide) _
  have hy (i) : D.graph (affineCoordinate 1 (r i)) (affineHarmonic (r i)) := by
    change WeightedPrimeBlocks.First 1 (affineCoordinate 1 (r i)) (affineHarmonic (r i))
    exact affineCoordinate_first 1 (r i) (by decide) (hr i)
  have hz (i) : D.graph (affineHarmonic (r i)) 0 :=
    WeightedPrimeBlocks.First.of_full (affineHarmonic_first (r i) (by have := hr i; omega))
  have h := D.unit_parabolic_independent S (silent_invariants t 1 (by decide))
    (coordinate 1 3) a (fun i => affineCoordinate 1 (r i))
    (fun i => affineHarmonic (r i)) hx ha hh hy hz hb
  have hL := h.map' (f := IsScalarTower.toAlgHom S ℂ⟦X⟧ (LaurentSeries ℂ))
    (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))
  have hK := independent_over_field v hL
  convert hK using 1
  funext o
  cases o <;> rfl

private theorem higher_coordinates (j : ℕ) (hj : 2 ≤ j)
    (hr : ∀ i, 5 ≤ r i)
    (hrlin : LinearIndependent ℚ (fun i => affineHarmonic (r i)))
    (htlin : LinearIndependent ℚ (fun i => halfAffine (t i))) :
    AlgebraicIndependent (extendedField (invariants t))
      (fun o => rationalLift (coordinates j r o)) := by
  let v := invariants t
  let S := SeedInvariantScalars.coefficientRing v
  have hbL := velocities_over_invariants r t hr hrlin htlin
  have hb : AlgebraicIndependent S (fun o => liftQ (velocities r o)) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom S ℂ⟦X⟧ (LaurentSeries ℂ))
    exact independent_over_ring v hbL
  have hx (o) : WeightedPrimeBlocks.First (2*j-1) (coordinates j r o) (velocities r o) := by
    rcases o with (_|i)
    · exact coordinate_first j 3 (by omega) (by decide)
    · exact affineCoordinate_first j (r i) (by omega) (hr i)
  have hz (o) : WeightedPrimeBlocks.First (2*j-1) (velocities r o) 0 := by
    rcases o with (_|i)
    · exact reference_invariant j hj
    · exact harmonic_invariant j (r i) hj (by have := hr i; omega)
  have h := (operation (2*j-1) (by omega)).linear_independent
    S (silent_invariants t (2*j-1) (by omega)) (coordinates j r) (velocities r) hx hz hb
  have hL := h.map' (f := IsScalarTower.toAlgHom S ℂ⟦X⟧ (LaurentSeries ℂ))
    (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))
  exact independent_over_field v hL

/-- Cancelling coordinates at any positive index remain independent after
adjoining all the chosen signed harmonic invariants. -/
theorem coordinates_over_invariants (j : ℕ) (hj : 0 < j)
    (hr : ∀ i, 5 ≤ r i)
    (hrlin : LinearIndependent ℚ (fun i => affineHarmonic (r i)))
    (htlin : LinearIndependent ℚ (fun i => halfAffine (t i))) :
    AlgebraicIndependent (field (generators t))
      (fun o => rationalLift (coordinates j r o)) := by
  have h : AlgebraicIndependent (extendedField (invariants t))
      (fun o => rationalLift (coordinates j r o)) := by
    by_cases h1 : j=1
    · subst j
      exact first_coordinates r t hr hrlin htlin
    · exact higher_coordinates r t j (by omega) hr hrlin htlin
  change AlgebraicIndependent ((extendedField (invariants t)).restrictScalars (RatFunc ℂ))
    (fun o => rationalLift (coordinates j r o)) at h
  rw [union_field] at h
  exact h

private theorem supported_raise {f : LaurentSeries ℂ} (hf : Supported id 0 f) (k : ℕ) :
    Supported id k f := by
  obtain ⟨v,hv,rfl⟩ := hf
  refine ⟨v,?_,rfl⟩
  intro d
  filter_upwards [hv d] with p h hp hd n hn
  have he := h hp hd n hn
  unfold allowance at he ⊢
  split_ifs at he ⊢ <;> omega

private theorem generators_supported (k : ℕ) :
    ∀ y ∈ generators t, Supported id k y := by
  rintro y (hy | ⟨i,rfl⟩)
  · exact seeds_uniform id k y hy
  · apply supported_raise _ k
    apply CrossConstants.odd_supported_full (half_affine_law (t i))
    simpa only [coeff_zero_eq_constantCoeff_apply] using half_affine_zero (t i)

/-- The original ordinary companions at every fixed positive index are
independent over all seed derivatives and the selected signed invariants. -/
theorem companions_over_invariants (j : ℕ) (hj : 0 < j)
    (hr : ∀ i, 5 ≤ r i)
    (hrlin : LinearIndependent ℚ (fun i => affineHarmonic (r i)))
    (htlin : LinearIndependent ℚ (fun i => halfAffine (t i))) :
    AlgebraicIndependent (field (generators t))
      (fun i => series (ordinaryCompanion (r i) j)) := by
  apply companions_of_coordinates_over j hj r hr
  · exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  · exact generators_supported t (2*j-1)
  · exact coordinates_over_invariants r t j hj hr hrlin htlin

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- The original ordinary companions and signed affine harmonic
corrections are jointly independent over every derivative of every seed. -/
theorem companions_joint_invariants (j : ℕ) (hj : 0 < j)
    (hr : ∀ i, 5 ≤ r i)
    (hrlin : LinearIndependent ℚ (fun i => affineHarmonic (r i)))
    (htlin : LinearIndependent ℚ (fun i => halfAffine (t i))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (ordinaryCompanion (r i) j))
        (fun i => rationalLift (halfAffine (t i)))) := by
  have h : AlgebraicIndependent (extendedField (invariants t))
      (fun i => series (ordinaryCompanion (r i) j)) := by
    exact Eq.mpr (congrArg
      (fun F : IntermediateField (RatFunc ℂ) (LaurentSeries ℂ) =>
        AlgebraicIndependent F (fun i => series (ordinaryCompanion (r i) j)))
      (union_field (invariants t)))
        (companions_over_invariants r t j hj hr hrlin htlin)
  apply AlgebraicIndependent.sumElim_iff.mpr
  refine ⟨half_affine_independent t htlin,?_⟩
  change AlgebraicIndependent
    (IntermediateField.adjoin (field seeds)
      (Set.range fun i => rationalLift (halfAffine (t i)))) _ at h
  exact h.restrictScalars (IsFractionRing.injective
    (Algebra.adjoin (field seeds) (Set.range fun i => rationalLift (halfAffine (t i))))
    (IntermediateField.adjoin (field seeds) (Set.range fun i => rationalLift (halfAffine (t i)))))

end
end BinomialPowerSums.Coincident.MixedOrdinary
