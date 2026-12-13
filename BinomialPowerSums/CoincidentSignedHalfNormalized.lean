import BinomialPowerSums.HalfOdd
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # The actual normalized odd harmonic family

The parameter `s` denotes exponent `s+1`. Division by the alternating
seed uses its integral power-series inverse, and division by `s+1`
removes the common linear factor from the first deformation coefficient.
-/
namespace BinomialPowerSums.Coincident.SignedHarmonicDigits
open PowerSeries HalfBlocks
open scoped PowerSeries
noncomputable section

def halfSeedZ (s : ℕ) : ℤ⟦X⟧ := mk (alternating (s+1))
def halfInverse (s : ℕ) : ℚ⟦X⟧ :=
  map (Int.castRingHom ℚ) (invOfUnit (halfSeedZ s) 1)
def halfNormalized (s : ℕ) : ℚ⟦X⟧ := H s * halfInverse s
def halfReduced (s : ℕ) : ℚ⟦X⟧ := C (1/((s:ℚ)+1))*halfNormalized s
def halfAffine (s : ℕ) : ℚ⟦X⟧ := halfReduced s-halfReduced 3

theorem half_seed_map (s : ℕ) : map (Int.castRingHom ℚ) (halfSeedZ s) = F s := by
  ext n
  simp [halfSeedZ,F]

theorem half_seed_inverse (s : ℕ) : F s * halfInverse s = 1 := by
  rw [← half_seed_map,halfInverse,← map_mul,
    mul_invOfUnit _ 1 (by simp [halfSeedZ]),map_one]

theorem half_inverse_seed (s : ℕ) : halfInverse s * F s = 1 := by
  rw [mul_comm,half_seed_inverse]

theorem half_seed_normalized (s : ℕ) : F s * halfNormalized s = H s := by
  rw [halfNormalized,mul_left_comm,half_seed_inverse,mul_one]

theorem half_inverse_integral (s p n : ℕ) (hp : p.Prime) :
    padicNorm p (coeff n (halfInverse s)) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [halfInverse,coeff_map,Int.coe_castRingHom]
  exact padicNorm.of_int _

@[simp] theorem half_inverse_zero (s : ℕ) : constantCoeff (halfInverse s) = 1 := by
  have h := congrArg constantCoeff (half_seed_inverse s)
  simpa only [map_mul,F_zero,one_mul,map_one] using h

@[simp] theorem half_normalized_zero (s : ℕ) :
    constantCoeff (halfNormalized s) = -2*((s:ℚ)+1) := by
  rw [halfNormalized,map_mul,H_zero,half_inverse_zero,mul_one]

@[simp] theorem half_reduced_zero (s : ℕ) : constantCoeff (halfReduced s) = -2 := by
  rw [halfReduced,map_mul,constantCoeff_C,half_normalized_zero]
  have hs : (s:ℚ)+1 ≠ 0 := by positivity
  field_simp

@[simp] theorem half_affine_zero (s : ℕ) : constantCoeff (halfAffine s) = 0 := by
  rw [halfAffine,map_sub,half_reduced_zero,half_reduced_zero,sub_self]

end
end BinomialPowerSums.Coincident.SignedHarmonicDigits
