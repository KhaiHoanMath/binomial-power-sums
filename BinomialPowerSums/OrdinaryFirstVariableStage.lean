import BinomialPowerSums.OrdinaryVariableStage
import BinomialPowerSums.OrdinaryFirstCorrected

/-! # Recovering first companions while retaining the harmonic reference

The quadratic correction gives an affine operation with distinguished
coordinate equal to the harmonic reference and distinguished velocity
equal to one. A second prime weight recovers the cubic reference row.
The final statement keeps the harmonic reference and every unused
harmonic velocity, as required by the higher-index induction.
-/

namespace BinomialPowerSums.Coincident.OrdinaryVariable
open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ

/-- One complete first-index step. The output retains the harmonic
reference together with all original prescribed rows and invariants. -/
theorem recover_first_stage {ι κ : Type*} [Finite ι] [Finite κ]
    (r : ι → ℕ) (hr : ∀ i,5 ≤ r i) (v : κ → ℚ⟦X⟧)
    (hv : ∀ k,WeightedPrimeBlocks.First 1 (v k) 0)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (affineHarmonic (r i)))
        (fun k ↦ rationalLift (v k)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun o : Option ι ↦
        rationalLift (o.elim HarmonicDigits.a (fun i ↦ U (r i-1) 1)))
        (fun k ↦ rationalLift (v k))) := by
  have ha : WeightedPrimeBlocks.First 1 HarmonicDigits.a 1 :=
    WeightedPrimeBlocks.First.of_full a_first
  have hone : liftQ (1:ℚ⟦X⟧) ∈ SeedInvariantScalars.coefficientRing v := by
    rw [map_one]
    exact one_mem _
  have hodd := GradedPrimeFlow.affine_replace
    (operation 1 (by decide)) (operation_silent 1 (by decide))
    HarmonicDigits.a 1 (fun i ↦ firstCorrected (r i))
    (fun i ↦ affineHarmonic (r i)) v ha
    (WeightedPrimeBlocks.First.const (by decide) (one_mem _))
    (fun i ↦ firstCorrected_first (r i) (hr i))
    (fun i ↦ WeightedPrimeBlocks.First.of_full
      (affineHarmonic_first (r i) (by have := hr i; omega)))
    hv hone one_ne_zero hi
  let z : Option ι ⊕ κ → ℚ⟦X⟧ :=
    Sum.elim (fun o ↦ o.elim HarmonicDigits.a (fun i ↦ firstCorrected (r i))) v
  have hz : AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (z i)) := by
    convert hodd using 1
    funext i
    cases i <;> rfl
  have hz₀ : ∀ i,WeightedPrimeBlocks.First 2 (z i) 0 := by
    rintro ((_ | i) | k)
    · exact ha.raise (by decide)
    · exact (firstCorrected_first (r i) (hr i)).raise (by decide)
    · exact (hv k).raise (by decide)
  have hu := GradedPrimeFlow.constant_replace
    (operation 2 (by decide)) (operation_silent 2 (by decide))
    (U 2 1) (C (amplitude 2 1)*F 2) z
    (row_first 2 1 (by decide)) (row_velocity_invariant 2 1 2 (by decide)) hz₀
    (SeedInvariantScalars.seedRing_mem z (row_velocity_mem 2 1 (by decide)))
    (row_velocity_ne_zero 2 1) hz
  let e : Option (Option ι) ⊕ κ → Option (Option ι ⊕ κ) :=
    Sum.elim (fun o ↦ o.elim none (fun i ↦ some (Sum.inl i)))
      (fun k ↦ some (Sum.inr k))
  have he : Function.Injective e := by
    intro i k hik
    cases i with
    | inl i =>
      cases k with
      | inl k => cases i <;> cases k <;> simp_all [e]
      | inr k => cases i <;> simp_all [e]
    | inr i =>
      cases k with
      | inl k => cases k <;> simp_all [e]
      | inr k => simp_all [e]
  let original : Option (Option ι) ⊕ κ → L :=
    Sum.elim (fun o ↦ rationalLift (o.elim (U 2 1)
      (fun o ↦ o.elim HarmonicDigits.a (fun i ↦ U (r i-1) 1))))
      (fun k ↦ rationalLift (v k))
  have hfull : AlgebraicIndependent (field seeds) original := by
    apply independent_of_mem_adjoin (hu.comp e he)
    let A := Algebra.adjoin (field seeds) (Set.range original)
    have hmem (o : Option (Option ι) ⊕ κ) : original o ∈ A :=
      Algebra.subset_adjoin (Set.mem_range_self o)
    have h₃ : rationalLift (U 2 1) ∈ A := hmem (Sum.inl none)
    have haref : rationalLift HarmonicDigits.a ∈ A := hmem (Sum.inl (some none))
    intro o
    rcases o with (_ | (_ | i)) | k
    · exact h₃
    · exact haref
    · change rationalLift (firstCorrected (r i)) ∈ A
      rw [firstCorrected,map_sub,map_mul,map_pow]
      have hc : rationalLift (C (((r i:ℚ)-3)/2)) ∈ A := by
        rw [rationalLift_C]
        exact A.algebraMap_mem
          (⟨_,SubfieldClass.ratCast_mem (field seeds) _⟩ : field seeds)
      exact A.sub_mem (lifted_coordinate_mem A 1 (r i-1)
        (by have := hr i; omega) h₃ (hmem (Sum.inl (some (some i)))))
        (A.mul_mem hc (A.pow_mem haref 2))
    · exact hmem (Sum.inr k)
  let q : Option ι ⊕ κ → Option (Option ι) ⊕ κ := Sum.map some id
  have hq : Function.Injective q :=
    Sum.map_injective.mpr ⟨Option.some_injective _,Function.injective_id⟩
  convert hfull.comp q hq using 1
  funext z
  cases z <;> rfl

end
end BinomialPowerSums.Coincident.OrdinaryVariable
