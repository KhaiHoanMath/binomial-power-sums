import BinomialPowerSums.CoincidentSignedVelocities
import BinomialPowerSums.WeightedHalfPrimeBlocks
import BinomialPowerSums.HalfPairData
import BinomialPowerSums.SharedPrimeAlternatingBounds

/-! # Actual alternating companion coordinates at every positive index

Removing the zero constant coefficient moves the first exceptional
index to `(p-1)/2`. Dividing by the seed and nonzero amplitude gives
the actual normalized odd harmonic quotient as the prime velocity.
-/
namespace BinomialPowerSums.Coincident.SignedHarmonicDigits
open PowerSeries Filter Finset Companions PrimeJet ArithmeticTransfer
open WeightedHalfPrimeBlocks
open scoped PowerSeries
noncomputable section

def shiftedRow (s j : ℕ) : ℚ⟦X⟧ := mk (fun n ↦ alternatingCompanion (s+1) j (n+1))

private theorem sign_norm (p : ℕ) (hp : p.Prime) :
    padicNorm p ((-1:ℚ)^((p+1)/2)) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rcases neg_one_pow_eq_or ℚ ((p+1)/2) with h | h <;> rw [h] <;> simp

private theorem scale_eq (p j : ℕ) (hj : 0 < j) :
    HalfBlocks.w p^(2*j-1) = (-1:ℚ)^((p+1)/2)*(p:ℚ)^(2*j-1) := by
  have hk : Odd (2*j-1) := ⟨j-1,by omega⟩
  rw [HalfBlocks.w,mul_pow,← pow_mul,mul_comm ((p+1)/2),pow_mul,hk.neg_one_pow]

theorem shifted_first (s j : ℕ) (hs : 1 ≤ s) (hj : 0 < j) :
    First (2*j-1) (shiftedRow s j) (C (HalfBlocks.amp s j)*HalfBlocks.H s) := by
  refine ⟨by omega,?_,?_⟩
  · filter_upwards [eventually_gt_atTop 2] with p ho hp
    let : Fact p.Prime := ⟨hp⟩
    have hodd := hp.odd_of_ne_two (by omega)
    obtain ⟨m,hm⟩ := hodd
    constructor
    · intro n hn
      simp only [shiftedRow,coeff_mk]
      exact alternating_all_before s j hp (by unfold HalfBlocks.m at hn; omega)
    · intro n hn
      simp only [shiftedRow,coeff_mk,scale_eq p j hj,mul_assoc,padicNorm.mul,
        sign_norm p hp,one_mul]
      simpa only [padicNorm.mul] using alternating_all_below s j hj (n := n+1) hp ho
        (by unfold HalfBlocks.m at hn; omega)
  · intro n
    filter_upwards [alternating_all_half s j hs hj n,eventually_gt_atTop 2] with p h ho hp
    let : Fact p.Prime := ⟨hp⟩
    have hodd := hp.odd_of_ne_two (by omega)
    obtain ⟨m,hm⟩ := hodd
    have hindex : HalfBlocks.m p+n+1=(p+1)/2+n := by unfold HalfBlocks.m; omega
    simp only [shiftedRow,coeff_mk,coeff_C_mul,HalfBlocks.H,HalfBlocks.amp,
      scale_eq p j hj,hindex]
    have hsq : ((-1:ℚ)^((p+1)/2))^2=1 := by
      rw [← pow_mul,mul_comm _ 2,pow_mul]; norm_num
    have hh := h hp
    have he : (-1:ℚ)^((p+1)/2)*((p:ℚ)^(2*j-1)*
        alternatingCompanion (s+1) j ((p+1)/2+n)-
        (-1:ℚ)^((p+1)/2)*((halfPrimeCoefficient s j:ℚ)/2)*oddCompanion (s+1) n) =
        ((-1:ℚ)^((p+1)/2)*(p:ℚ)^(2*j-1))*
          alternatingCompanion (s+1) j ((p+1)/2+n)-
          ((halfPrimeCoefficient s j:ℚ)/2)*oddCompanion (s+1) n := by
      linear_combination -((halfPrimeCoefficient s j:ℚ)/2)*oddCompanion (s+1) n*hsq
    rw [← he,padicNorm.mul,sign_norm p hp,one_mul]
    exact hh

def coordinate (s j : ℕ) : ℚ⟦X⟧ :=
  C ((((s:ℚ)+1)*HalfBlocks.amp s j)⁻¹)*(halfInverse s*shiftedRow s j)

theorem coordinate_first (s j : ℕ) (hs : 1 ≤ s) (hj : 0 < j)
    (hjs : j < (s+1)/2) : First (2*j-1) (coordinate s j) (halfReduced s) := by
  have ha : HalfBlocks.amp s j ≠ 0 := (HalfBlocks.amp_pos hjs).ne'
  have hr : (s:ℚ)+1 ≠ 0 := by positivity
  have hi := First.const (by omega : 0 < 2*j-1)
    (half_inverse_mem s FullPrimeBlocks.window 0)
  have hc := First.rational_constant (by omega : 0 < 2*j-1)
    ((((s:ℚ)+1)*HalfBlocks.amp s j)⁻¹)
  have h := hc.mul (hi.mul (shifted_first s j hs hj))
  have he : C ((((s:ℚ)+1)*HalfBlocks.amp s j)⁻¹)*
      (halfInverse s*(C (HalfBlocks.amp s j)*HalfBlocks.H s)) = halfReduced s := by
    unfold halfReduced halfNormalized
    calc
      _ = (C ((((s:ℚ)+1)*HalfBlocks.amp s j)⁻¹)*C (HalfBlocks.amp s j))*
          (HalfBlocks.H s*halfInverse s) := by ring
      _ = _ := by
        rw [← map_mul]
        congr 2
        field_simp
  simpa only [coordinate,zero_mul,zero_add,he] using h

def affineCoordinate (s : ℕ) : ℚ⟦X⟧ := coordinate s 1-coordinate 3 1

theorem affine_coordinate_first (s : ℕ) (hs : 3 ≤ s) :
    First 1 (affineCoordinate s) (halfAffine s) := by
  simpa only [affineCoordinate,halfAffine] using
    (coordinate_first s 1 (by omega) (by decide) (by omega)).sub
      (coordinate_first 3 1 (by decide) (by decide) (by decide))

theorem reduced_invariant (s j : ℕ) (hj : 2 ≤ j) :
    First (2*j-1) (halfReduced s) 0 :=
  (First.of_half (half_reduced_first s)).raise (by omega)

theorem affine_invariant (s : ℕ) : First 1 (halfAffine s) 0 :=
  First.of_half (half_affine_first s)

end
end BinomialPowerSums.Coincident.SignedHarmonicDigits
