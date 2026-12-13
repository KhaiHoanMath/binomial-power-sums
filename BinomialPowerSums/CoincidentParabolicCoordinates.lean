import BinomialPowerSums.CoincidentHarmonicSeparation
import BinomialPowerSums.CoincidentOrdinaryBlocks

/-! # A parabolic prime-block action on three normalized companion differences -/
namespace BinomialPowerSums.Coincident.HarmonicDigits
open PowerSeries PrimeJet SharedPrime FullPrimeBlocks OrdinaryBlocks
open scoped PowerSeries
noncomputable section

theorem inverse_const (r : ℕ) : Both (inverse r) 0 0 := by
  apply Both.const
  unfold inverse
  apply of_integral
  intro n
  simp only [coeff_map]
  exact ⟨_,rfl⟩

theorem seed_eq (s : ℕ) : F s = seed (s+1) := by ext n; simp [F]

theorem harmonic_eq (s : ℕ) : H s = harmonic (s+1) := rfl

theorem normalized_first (s : ℕ) : First (normalized (s+1)) (C (s+1:ℚ)) := by
  have h := (H_first s).mul (inverse_const (s+1)).toFirst
  simpa only [mul_zero,add_zero,seed_eq,harmonic_eq,normalized,
    mul_assoc,seed_inverse,mul_one] using h

def scaling (s : ℕ) : ℚ⟦X⟧ :=
  C ((4*α 2*α s)⁻¹) * (inverse 3*inverse (s+1))

def Y (s : ℕ) : ℚ⟦X⟧ := scaling s * W 2 s 1

theorem scaling_const (s : ℕ) : Both (scaling s) 0 0 := by
  have h := (C_const ((4*α 2*α s)⁻¹)).mul
    ((inverse_const 3).mul (inverse_const (s+1)))
  simpa [scaling] using h

theorem scaling_A (s : ℕ) : scaling s*A 2 s = normalized (s+1)-normalized 3 := by
  have hα : 4*α 2*α s ≠ 0 := by rw [alpha_formula,alpha_formula]; positivity
  have hi : C ((4*α 2*α s)⁻¹) * C (4*α 2*α s) = (1:ℚ⟦X⟧) := by
    rw [← map_mul,inv_mul_cancel₀ hα,map_one]
  have h3 : inverse 3*F 2 = 1 := by rw [seed_eq]; exact inverse_seed 3
  have hs : inverse (s+1)*F s = 1 := by rw [seed_eq]; exact inverse_seed (s+1)
  unfold scaling A
  rw [first_alpha,first_alpha]
  have ha : 4*α s*α 2 = 4*α 2*α s := by ring
  rw [ha]
  calc
    _ = (C ((4*α 2*α s)⁻¹)*C (4*α 2*α s)) *
        ((inverse 3*F 2)*(H s*inverse (s+1))-
          (inverse (s+1)*F s)*(H 2*inverse 3)) := by ring
    _ = _ := by rw [hi,h3,hs]; simp only [one_mul,harmonic_eq,normalized]

theorem Y_first (s : ℕ) (hs : 1 ≤ s) :
    First (Y s) (normalized (s+1)-normalized 3) := by
  have h := (scaling_const s).toFirst.mul (W_first 2 s (by decide) hs)
  simpa only [Y,zero_mul,zero_add,scaling_A] using h

def x : ℚ⟦X⟧ := Y 3
def a : ℚ⟦X⟧ := normalized 4-normalized 3
def y₀ : ℚ⟦X⟧ := Y 4-C (2:ℚ)*Y 3
def y₁ : ℚ⟦X⟧ := Y 5-C (3:ℚ)*Y 3

private theorem first_sub {f g u v : ℚ⟦X⟧} (hf : First f u) (hg : First g v) :
    First (f-g) (u-v) := by
  have hn := (C_const (-1)).toFirst.mul hg
  have ha := hf.add hn
  simpa [sub_eq_add_neg] using ha

theorem x_first : First x a := Y_first 3 (by decide)

theorem a_first : First a 1 := by
  have h := first_sub (normalized_first 3) (normalized_first 2)
  norm_num [a,← map_sub] at h ⊢
  exact h

theorem y₀_first : First y₀ B5 := by
  have h := first_sub (Y_first 4 (by decide))
    ((C_const 2).toFirst.mul (Y_first 3 (by decide)))
  convert h using 1
  · rfl
  · simp only [B5,zero_mul,zero_add,map_ofNat]
    ring

theorem y₁_first : First y₁ B6 := by
  have h := first_sub (Y_first 5 (by decide))
    ((C_const 3).toFirst.mul (Y_first 3 (by decide)))
  convert h using 1
  · rfl
  · simp only [B6,zero_mul,zero_add,map_ofNat]
    ring

theorem B5_first : First B5 0 := by
  have h := first_sub (first_sub (normalized_first 4)
    ((C_const 2).toFirst.mul (normalized_first 3)))
    ((C_const (-1)).toFirst.mul (normalized_first 2))
  norm_num [← map_mul,← map_sub,← map_add] at h
  simpa [B5] using h

theorem B6_first : First B6 0 := by
  have h := first_sub (first_sub (normalized_first 5)
    ((C_const 3).toFirst.mul (normalized_first 3)))
    ((C_const (-2)).toFirst.mul (normalized_first 2))
  norm_num [← map_mul,← map_sub,← map_add] at h
  simpa [B6] using h

end
end BinomialPowerSums.Coincident.HarmonicDigits
