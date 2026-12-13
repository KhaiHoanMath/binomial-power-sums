import BinomialPowerSums.CoincidentSignedHalfDigits
import BinomialPowerSums.CoincidentOddDigitIndependence
import BinomialPowerSums.CoincidentFourRecovery
import BinomialPowerSums.HalfDirections

/-! # Actual signed harmonic velocities and their first half-prime flow -/
namespace BinomialPowerSums.Coincident.SignedHarmonicDigits
open PowerSeries PrimeJet HalfBlocks HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem half_inverse_mem (s : ℕ) (M : ℕ → ℕ) (k : ℕ) :
    halfInverse s ∈ rationalRing M k := by
  unfold halfInverse
  apply of_integral
  intro n
  simp only [coeff_map]
  exact ⟨_,rfl⟩

theorem half_normalized_first (s : ℕ) :
    HalfBlocks.First (halfNormalized s) (C (2*((s:ℚ)+1))) := by
  have hi := (HalfBlocks.Both.const (half_inverse_mem s id 0)).toFirst
  have h := (HalfBlocks.odd_first s).mul hi
  have he : (C (2*((s:ℚ)+1))*HalfBlocks.F s)*halfInverse s =
      C (2*((s:ℚ)+1)) := by rw [mul_assoc,half_seed_inverse,mul_one]
  simpa only [halfNormalized,mul_zero,add_zero,he] using h

theorem half_reduced_first (s : ℕ) : HalfBlocks.First (halfReduced s) (C 2) := by
  have hc := (HalfBlocks.Both.const
    (HarmonicDigits.C_mem (1/((s:ℚ)+1)) id 0)).toFirst
  have h := hc.mul (half_normalized_first s)
  have he : C (1/((s:ℚ)+1))*C (2*((s:ℚ)+1)) = (C 2 : ℚ⟦X⟧) := by
    rw [← map_mul]
    congr 1
    have hs : (s:ℚ)+1 ≠ 0 := by positivity
    field_simp
  simpa only [halfReduced,zero_mul,zero_add,he] using h

theorem half_affine_first (s : ℕ) : HalfBlocks.First (halfAffine s) 0 := by
  have hc := (HalfBlocks.Both.const (HarmonicDigits.C_mem (-1) id 0)).toFirst
  have h := (half_reduced_first s).add (hc.mul (half_reduced_first 3))
  simpa only [halfAffine,map_neg,map_one,neg_one_mul,zero_mul,zero_add,
    sub_eq_add_neg,add_neg_cancel] using h

/-- Adding back the common nonzero constant term preserves independence. -/
theorem half_reduced_linearIndependent {ι : Type*} (s : ι → ℕ)
    (hlin : LinearIndependent ℚ (fun i ↦ halfAffine (s i))) :
    LinearIndependent ℚ (fun i ↦ halfReduced (s i)) := by
  classical
  rw [linearIndependent_iff'] at hlin ⊢
  intro t q hq i hi
  have hz := congrArg constantCoeff hq
  simp only [map_sum,constantCoeff_smul,half_reduced_zero,smul_eq_mul,map_zero] at hz
  have hsum : ∑ k ∈ t, q k = 0 := by
    rw [← Finset.sum_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right (by norm_num)
  apply hlin t q ?_ i hi
  simp only [halfAffine,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hq,hsum,
    zero_smul,sub_self]

theorem half_affine_independent {ι : Type*} (s : ι → ℕ)
    (hlin : LinearIndependent ℚ (fun i ↦ halfAffine (s i))) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (halfAffine (s i))) :=
  OddDigitLaw.independent_of_linearIndependent _ (fun i ↦ half_affine_law (s i)) hlin

theorem half_reduced_independent {ι : Type*} (s : ι → ℕ)
    (hlin : LinearIndependent ℚ (fun i ↦ halfAffine (s i))) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (halfReduced (s i))) :=
  OddDigitLaw.independent_of_linearIndependent _ (fun i ↦ half_reduced_law (s i))
    (half_reduced_linearIndependent s hlin)

end
end BinomialPowerSums.Coincident.SignedHarmonicDigits
