import BinomialPowerSums.CoincidentHigherCoordinates
import BinomialPowerSums.PartialPrimeFlow

/-! # Independent linear prime flows at every higher companion index -/
namespace BinomialPowerSums.Coincident.HigherIndex
open PowerSeries PrimeJet CompanionJets HarmonicDigits WeightedPrimeBlocks
open FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

def velocities {ι : Type*} (r : ι → ℕ) : Option ι → ℚ⟦X⟧ :=
  fun o ↦ o.elim a (fun i ↦ affineHarmonic (r i))

theorem velocities_linearIndependent {ι : Type*} (r : ι → ℕ)
    (hlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i))) :
    LinearIndependent ℚ (velocities r) := by
  have ha : a ∉ Submodule.span ℚ (Set.range fun i ↦ affineHarmonic (r i)) := by
    intro hm
    have hzall : ∀ x ∈ Submodule.span ℚ (Set.range fun i ↦ affineHarmonic (r i)),
        coeff 1 x=0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        exact affineHarmonic_one _
      | zero => simp
      | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
      | smul c x _ hx => rw [coeff_smul,hx,smul_zero]
    have he : coeff 1 a=1 := by
      rw [a,map_sub,normalized_one,normalized_one]
      norm_num
    exact one_ne_zero (he.symm.trans (hzall a hm))
  exact linearIndependent_option.mpr ⟨hlin,ha⟩

theorem velocities_independent {ι : Type*} (r : ι → ℕ) (hr : ∀ i, 0 < r i)
    (hlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i))) :
    AlgebraicIndependent (field seeds) (fun o ↦ rationalLift (velocities r o)) := by
  apply digit_independent_of_linearIndependent _ _ (velocities_linearIndependent r hlin)
  rintro (_|i)
  · exact ((normalized_digitLaw 4 (by decide)).sub
      (normalized_digitLaw 3 (by decide))).eventual
  · exact affineHarmonic_law _ (hr i)

def coordinates {ι : Type*} (j : ℕ) (r : ι → ℕ) : Option ι → ℚ⟦X⟧ :=
  fun o ↦ o.elim (coordinate j 3) (fun i ↦ affineCoordinate j (r i))

def operation (k : ℕ) (hk : 0 < k) : PartialPrimeFlow.Operation where
  graph := WeightedPrimeBlocks.First k
  zero := WeightedPrimeBlocks.First.const hk (zero_mem _)
  add := WeightedPrimeBlocks.First.add
  mul := WeightedPrimeBlocks.First.mul
  zero_image := WeightedPrimeBlocks.First.zero

theorem operation_silent (k : ℕ) (hk : 0 < k) :
    (operation k hk).Silent seedCoefficientRing := by
  intro c hc φ
  exact WeightedPrimeBlocks.First.const hk (project_mem (seedCoefficientRing_le hc) φ)

set_option backward.isDefEq.respectTransparency false in
/-- At every index at least two, invariant harmonic velocities give
independent actual cancelling coordinates, for arbitrary index types. -/
theorem coordinates_independent {ι : Type*} (j : ℕ) (hj : 2 ≤ j) (r : ι → ℕ)
    (hr : ∀ i, 5 ≤ r i)
    (hlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i))) :
    AlgebraicIndependent (field seeds) (fun o ↦ rationalLift (coordinates j r o)) := by
  have hbL := velocities_independent r (fun i ↦ by have := hr i; omega) hlin
  have hb : AlgebraicIndependent seedCoefficientRing (fun o ↦ liftQ (velocities r o)) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom seedCoefficientRing ℂ⟦X⟧ (LaurentSeries ℂ))
    exact independent_over_seed_ring hbL
  have hx (o) : WeightedPrimeBlocks.First (2*j-1) (coordinates j r o) (velocities r o) := by
    rcases o with (_|i)
    · exact coordinate_first j 3 (by omega) (by decide)
    · exact affineCoordinate_first j (r i) (by omega) (hr i)
  have hz (o) : WeightedPrimeBlocks.First (2*j-1) (velocities r o) 0 := by
    rcases o with (_|i)
    · exact reference_invariant j hj
    · exact harmonic_invariant j (r i) hj (by have := hr i; omega)
  have h := (operation (2*j-1) (by omega)).linear_independent
    seedCoefficientRing (operation_silent (2*j-1) (by omega))
    (coordinates j r) (velocities r) hx hz hb
  have hL := h.map' (f := IsScalarTower.toAlgHom seedCoefficientRing ℂ⟦X⟧ (LaurentSeries ℂ))
    (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))
  exact independent_over_seed_field hL

end
end BinomialPowerSums.Coincident.HigherIndex
