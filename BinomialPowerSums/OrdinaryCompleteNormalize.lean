import BinomialPowerSums.OrdinaryCompleteRank
import BinomialPowerSums.OrdinaryWeightedFirst

/-!
# First two coefficients and odd velocities after amplitude normalization
-/

namespace BinomialPowerSums.Coincident.DigitTangent.Triples

open Finset PowerSeries Companions PrimeJet.SharedPrime HarmonicDigits HigherIndex
  WeightedPrimeBlocks OrdinaryBlocks
open scoped PowerSeries
noncomputable section

def unitRow (s j : ℕ) : ℚ⟦X⟧ := C (amplitude s j)⁻¹ * ratio (s+1) j

theorem unitRow_eq (s j : ℕ) :
    unitRow s j = C (amplitude s j)⁻¹ * (U s j * HarmonicDigits.inverse (s+1)) := rfl

theorem unitRow_seed (s j : ℕ) :
    F s * unitRow s j = C (amplitude s j)⁻¹ * U s j := by
  rw [unitRow_eq,mul_left_comm,seed_eq,mul_left_comm (seed _),seed_inverse,mul_one]

private theorem row_one (s j : ℕ) : ordinaryCompanion (s+1) j 1 = amplitude s j := by
  simp only [ordinaryCompanion, ordinarySeries, row]
  simp [Finset.sum_range_succ, side, reciprocalWeight,coeff_geometric_pow,amplitude]
  ring

theorem unit_normal (s j : ℕ) (hj : 0 < j) : Normal (unitRow s j) := by
  have h0 := congrArg (coeff 0) (unitRow_seed s j)
  have h1 := congrArg (coeff 1) (unitRow_seed s j)
  have hz : coeff 0 (F s) = 1 := by simp [F,ordinary]
  have hu : coeff 0 (U s j) = 0 := by
    rw [U,coeff_mk]
    simp [ordinaryCompanion,ordinarySeries,row,side,coeff_one,show 2*j ≠ 0 by omega]
  rw [prod0,hz,one_mul,coeff_C_mul,hu,mul_zero] at h0
  rw [prod1,h0,hz,mul_zero,one_mul,add_zero,coeff_C_mul,U,coeff_mk,row_one,
    inv_mul_cancel₀ (amplitude_pos s j).ne'] at h1
  exact ⟨h0,h1⟩

def bend (r : ℕ) : ℚ := 1/4 + (2^r-1)/(r+1:ℚ)

theorem second_coeff (s : ℕ) : coeff 2 (unitRow s 1) = bend (s+1) := by
  have h := congrArg (coeff 2) (unitRow_seed s 1)
  have hz : coeff 0 (F s) = 1 := by simp [F,ordinary]
  have hf : coeff 1 (F s) = 2 := by simp [F,ordinary,Finset.sum_range_succ]; norm_num
  have hu := unit_normal s 1 (by decide)
  rw [prod2,hz,hf,hu.1,hu.2,mul_zero,one_mul,add_zero,mul_one,coeff_C_mul,
    show amplitude s 1 = α s from rfl, show coeff 2 (U s 1) = β s by rw [U,coeff_mk]; rfl,
    alpha_formula,beta_formula] at h
  rw [eq_sub_of_add_eq h]
  unfold bend
  push_cast
  field_simp
  ring

theorem low_first (s : ℕ) : First 3 (unitRow s 1) 0 := by
  have h := (First.rational_constant (by decide : 0 < 3) (amplitude s 1)⁻¹).mul
    ((row_invariant (s:=s) (i:=1) (j:=2) (by decide) (by decide)).mul
      (First.const (by decide) (inverse_mem (s+1) FullPrimeBlocks.window 0)))
  simpa only [unitRow_eq,zero_mul,mul_zero,add_zero] using h

theorem coordinate_unit (s j : ℕ) :
    HigherIndex.coordinate j s = unitRow s j - unitRow 2 j := by
  let d : ℚ := 2^(2*j)*amplitude 2 j*amplitude s j
  have ha : d⁻¹ * (first 2 j : ℚ) = (amplitude s j)⁻¹ := by
    have h := (amplitude_pos 2 j).ne'
    have k := (amplitude_pos s j).ne'
    rw [first_amplitude]
    dsimp [d]
    field_simp
  have hb : d⁻¹ * (first s j : ℚ) = (amplitude 2 j)⁻¹ := by
    have h := (amplitude_pos 2 j).ne'
    have k := (amplitude_pos s j).ne'
    rw [first_amplitude]
    dsimp [d]
    field_simp
  have h3 : HarmonicDigits.inverse 3 * F 2 = 1 := by rw [seed_eq]; exact inverse_seed 3
  have hs : HarmonicDigits.inverse (s+1) * F s = 1 := by rw [seed_eq,inverse_seed]
  change C d⁻¹ * (HarmonicDigits.inverse 3 * HarmonicDigits.inverse (s+1)) * W 2 s j = _
  rw [W]
  calc
    _ = C (d⁻¹ * (first 2 j : ℚ)) * (HarmonicDigits.inverse 3 * F 2) *
        (U s j * HarmonicDigits.inverse (s+1)) -
        C (d⁻¹ * (first s j : ℚ)) * (HarmonicDigits.inverse (s+1) * F s) *
        (U 2 j * HarmonicDigits.inverse 3) := by rw [map_mul,map_mul]; ring
    _ = _ := by rw [ha,hb,hs,h3,mul_one,mul_one]; rfl

theorem difference_first (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    First 3 (unitRow s 2-unitRow t 2) (normalized (s+1)-normalized (t+1)) := by
  have h := (coordinate_first 2 s (by decide) hs).sub (coordinate_first 2 t (by decide) ht)
  rwa [coordinate_unit,coordinate_unit,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h

end
end BinomialPowerSums.Coincident.DigitTangent.Triples
