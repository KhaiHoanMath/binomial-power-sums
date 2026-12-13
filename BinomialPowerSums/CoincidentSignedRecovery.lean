import BinomialPowerSums.CoincidentSignedIndependence

/-! # Recovering the actual alternating companions from their flows -/
namespace BinomialPowerSums.Coincident.SignedHarmonicDigits
open PowerSeries PrimeJet CompanionJets Companions HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem half_seed_field (s : ℕ) (hs : 2 ≤ s) :
    rationalLift (HalfBlocks.F s) ∈ field seeds := by
  obtain ⟨k,rfl⟩ : ∃ k, s=k+2 := ⟨s-2,by omega⟩
  apply IntermediateField.subset_adjoin
  refine ⟨.alternating k,⟨0,by simp [Label.width]⟩,rfl,0,?_⟩
  rw [rationalLift_apply,HalfBlocks.F,lift_mk]
  change series (alternatingCompanion (k+3) 0) = _
  congr 1
  funext n
  exact alternatingCompanion_zero (k+3) n

theorem half_inverse_field (s : ℕ) (hs : 2 ≤ s) :
    rationalLift (halfInverse s) ∈ field seeds := by
  have hm : rationalLift (halfInverse s)*rationalLift (HalfBlocks.F s)=1 := by
    rw [← map_mul,half_inverse_seed,map_one]
  have he : rationalLift (halfInverse s)=(rationalLift (HalfBlocks.F s))⁻¹ :=
    (mul_eq_one_iff_eq_inv₀ (right_ne_zero_of_mul_eq_one hm)).mp hm
  exact Eq.mpr (congrArg (fun z : LaurentSeries ℂ ↦ z ∈ field seeds) he)
    (inv_mem (half_seed_field s hs))

private theorem alternating_series_zero (r : ℕ) : alternatingSeries r 0 = 1 := by
  simp [alternatingSeries,row,side]

private theorem companion_zero_row (r j : ℕ) (hj : 0 < j) :
    alternatingCompanion r j 0 = 0 := by
  rw [alternatingCompanion,alternating_series_zero,coeff_one,if_neg (by omega)]

private theorem shifted_mk_mul_X (f : ℕ → ℚ) (hf : f 0=0) :
    mk (fun n ↦ f (n+1))*X = mk f := by
  ext n
  cases n with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,mul_zero,
      constantCoeff_mk]
    exact hf.symm
  | succ n =>
    rw [← pow_one (X : ℚ⟦X⟧),coeff_mul_X_pow]
    simp only [coeff_mk]

theorem shifted_row_eq (s j : ℕ) (hj : 0 < j) :
    shiftedRow s j*X = HalfBlocks.row s j :=
  shifted_mk_mul_X (alternatingCompanion (s+1) j) (companion_zero_row (s+1) j hj)

private theorem X_field : rationalLift (X : ℚ⟦X⟧) ∈ field seeds := by
  simpa only [rationalLift_apply,liftQ,PowerSeries.map_X] using
    FullPrimeBlocks.seedCoefficientRing_field FullPrimeBlocks.seedCoefficientRing_X

private theorem X_nonzero : rationalLift (X : ℚ⟦X⟧) ≠ 0 := by
  change (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)) (PowerSeries.map (algebraMap ℚ ℂ) X) ≠ 0
  rw [PowerSeries.map_X]
  exact (map_ne_zero_iff _ (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))).mpr X_ne_zero

private theorem base_mem (A : Subalgebra (field seeds) (LaurentSeries ℂ))
    {z : LaurentSeries ℂ} (hz : z ∈ field seeds) : z ∈ A :=
  A.algebraMap_mem (⟨z,hz⟩ : field seeds)

private theorem constant_mem (A : Subalgebra (field seeds) (LaurentSeries ℂ)) (q : ℚ) :
    rationalLift (C q) ∈ A := by
  rw [rationalLift_C]
  have h := A.algebraMap_mem (q : field seeds)
  rwa [map_ratCast] at h

theorem coordinate_mem (A : Subalgebra (field seeds) (LaurentSeries ℂ))
    (s j : ℕ) (hs : 2 ≤ s) (hj : 0 < j)
    (hu : rationalLift (HalfBlocks.row s j) ∈ A) : rationalLift (coordinate s j) ∈ A := by
  have hrow := congrArg rationalLift (shifted_row_eq s j hj)
  rw [map_mul] at hrow
  have he : rationalLift (shiftedRow s j) =
      rationalLift (HalfBlocks.row s j)*(rationalLift (X : ℚ⟦X⟧))⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ X_nonzero).mpr hrow
  have hv : rationalLift (shiftedRow s j) ∈ A := by
    rw [he]
    exact A.mul_mem hu (base_mem A (inv_mem X_field))
  rw [coordinate,map_mul,map_mul]
  exact A.mul_mem (constant_mem A _)
    (A.mul_mem (base_mem A (half_inverse_field s hs)) hv)

theorem finite_higher_companions {ι : Type*} [Finite ι] (j : ℕ) (hj : 2 ≤ j)
    (s : ι → ℕ) (hs : ∀ i, 2 ≤ s i) (hjs : ∀ i, j < (s i+1)/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfAffine (s i))) :
    AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (HalfBlocks.row (s i) j)) := by
  apply independent_of_mem_adjoin (higher_coordinates_independent j hj s
    (fun i ↦ by have := hs i; omega) hjs hlin)
  intro i
  exact coordinate_mem _ (s i) j (hs i) (by omega)
    (Algebra.subset_adjoin (Set.mem_range_self i))

def firstFamily {ι : Type*} (s : ι → ℕ) : Option ι → LaurentSeries ℂ :=
  fun o ↦ o.elim (rationalLift (HalfBlocks.row 3 1))
    (fun i ↦ rationalLift (HalfBlocks.row (s i) 1))

theorem finite_first_family {ι : Type*} [Finite ι] (s : ι → ℕ) (hs : ∀ i, 3 ≤ s i)
    (hlin : LinearIndependent ℚ (fun i ↦ halfAffine (s i))) :
    AlgebraicIndependent (field seeds) (firstFamily s) := by
  apply independent_of_mem_adjoin (first_coordinates_independent s hs hlin)
  let A := Algebra.adjoin (field seeds) (Set.range (firstFamily s))
  have hu (o : Option ι) : firstFamily s o ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self o)
  have h₃ : rationalLift (coordinate 3 1) ∈ A :=
    coordinate_mem A 3 1 (by decide) (by decide) (hu none)
  intro o
  cases o with
  | none => exact h₃
  | some i =>
    change rationalLift (affineCoordinate (s i)) ∈ A
    rw [affineCoordinate,map_sub]
    exact A.sub_mem (coordinate_mem A (s i) 1 (by have := hs i; omega)
      (by decide) (hu (some i))) h₃

/-- At any fixed positive companion index, rational independence of the
explicit normalized odd invariants gives algebraic independence of the
actual alternating companions over all seed derivatives. -/
theorem companions_of_linearIndependent {ι : Type*} (j : ℕ) (hj : 0 < j)
    (s : ι → ℕ) (hs : ∀ i, 2 ≤ s i) (hjs : ∀ i, j < (s i+1)/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfAffine (s i))) :
    AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (HalfBlocks.row (s i) j)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let : Fintype t := ht.fintype
  have hl := hlin.comp (fun i : t ↦ i.val) Subtype.val_injective
  by_cases hj1 : j=1
  · subst j
    have h := finite_first_family (fun i : t ↦ s i.val)
      (fun i ↦ by have := hjs i.val; omega) hl
    exact h.comp some (Option.some_injective _)
  · exact finite_higher_companions j (by omega) (fun i : t ↦ s i.val)
      (fun i ↦ hs i.val) (fun i ↦ hjs i.val) hl

end
end BinomialPowerSums.Coincident.SignedHarmonicDigits
