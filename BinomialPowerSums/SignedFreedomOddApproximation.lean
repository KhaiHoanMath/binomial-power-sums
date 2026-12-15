import BinomialPowerSums.SignedFreedomOddTransform
import BinomialPowerSums.FourierTails

/-!
# The deformation error on an odd row

The two Fourier tails vanish to order at least the exponent. Together
with the half-lattice identity this determines the Taylor coefficients
of the finite row through degree `r - 1`.
-/

namespace BinomialPowerSums.SignedFreedom.Odd

open Finset Filter Asymptotics FourierBeta
open scoped FourierTransform Topology

noncomputable section

/-- The deformation of the finite signed odd row, including the sinc factors. -/
def oddRow (r n : ℕ) (t : ℝ) : ℂ :=
  (-1:ℂ)^n * ∑ k ∈ range (2*n+1+1), (-1:ℂ)^k * kernel (2*n+1) k t ^ r

private theorem sum_block_error (f : ℤ → ℂ) (N : ℕ)
    (hs : Summable (fun j : ℕ ↦ ‖f (-(j+1:ℤ))‖ + ‖f ((j+(N+1):ℕ):ℤ)‖)) :
    Summable f ∧
      ‖(∑ k ∈ range (N+1), f k) - ∑' k : ℤ, f k‖ ≤
        ∑' j : ℕ, (‖f (-(j+1:ℤ))‖ + ‖f ((j+(N+1):ℕ):ℤ)‖) := by
  let left := fun j : ℕ ↦ f (-(j+1:ℤ))
  let right := fun j : ℕ ↦ f ((j+(N+1):ℕ):ℤ)
  have hL : Summable (fun j ↦ ‖left j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ le_add_of_nonneg_right (norm_nonneg _)) hs
  have hR : Summable (fun j ↦ ‖right j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ le_add_of_nonneg_left (norm_nonneg _)) hs
  have hnat : Summable (fun j : ℕ ↦ f j) := (summable_nat_add_iff (N+1)).mp hR.of_norm
  refine ⟨hnat.of_nat_of_neg_add_one hL.of_norm, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hnat hL.of_norm, ← hnat.sum_add_tsum_nat_add (N+1)]
  change ‖_ - ((_ + ∑' j, right j) + ∑' j, left j)‖ ≤ ∑' j, (‖left j‖+‖right j‖)
  rw [show (∑ k ∈ range (N+1), f k) - (((∑ k ∈ range (N+1), f k) + ∑' j, right j) + ∑' j, left j)
      = -((∑' j, left j)+(∑' j, right j)) by abel, norm_neg, hL.tsum_add hR]
  exact (norm_add_le _ _).trans (add_le_add (norm_tsum_le_tsum_norm hL) (norm_tsum_le_tsum_norm hR))

set_option maxHeartbeats 650000 in
/-- The Fourier transform of the modulated slice is absolutely summable, and the signed
bilateral series agrees with the finite Fourier row up to an error of order `|t|^r`. -/
private theorem oddRow_error (r n : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, ∀ t : ℝ, |t| ≤ 1/2 →
      Summable (fun m : ℤ ↦ (kernel (2*n+1) ((n:ℤ)+m) t)^r) ∧
      ‖oddRow r n t -
        ∑' m : ℤ, (-1:ℂ)^m*(kernel (2*n+1) ((n:ℤ)+m) t)^r‖ ≤ C*|t|^r := by
  obtain ⟨C,hC⟩ := kernel_tail_norm_sum (2*n+1) r hr
  refine ⟨C, fun t ht ↦ ?_⟩
  let f := fun k : ℤ ↦ kernel (2*n+1) k t ^ r
  let g := fun k : ℤ ↦ (-1:ℂ)^(k-(n:ℤ))*f k
  have hg (k : ℤ) : ‖g k‖ = ‖f k‖ := by simp [g, norm_zpow]
  obtain ⟨hs, hsum⟩ := hC t ht
  let T := fun j : ℕ ↦ ‖f (-(j+1:ℤ))‖ + ‖f ((j+(2*n+1+1):ℕ):ℤ)‖
  have posIndex (j : ℕ) : j + (2*n+1+1) = 2*n+1+j+1 := by omega
  have negIndex (j : ℕ) : -(j+1:ℤ) = -((j+1:ℕ):ℤ) := by push_cast; rfl
  have hT : Summable T := by simpa only [T, f, posIndex, negIndex] using hs
  have bound : (∑' j, T j) ≤ C*|t|^r := by
    simpa only [T, f, posIndex, negIndex] using hsum
  have hf := (sum_block_error f (2*n+1) hT).1
  refine ⟨(Equiv.addLeft (n:ℤ)).summable_iff.mpr hf, ?_⟩
  have hg' := sum_block_error g (2*n+1) (by simpa only [hg] using hT)
  have hrect : oddRow r n t = ∑ k ∈ range (2*n+1+1), g k := by
    rw [oddRow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [g, f, zpow_sub₀ (by norm_num : (-1:ℂ) ≠ 0), zpow_natCast, div_eq_mul_inv,
      ← inv_pow, inv_neg_one]
    ring
  have hshift : (∑' m : ℤ, (-1:ℂ)^m*(kernel (2*n+1) ((n:ℤ)+m) t)^r) = ∑' k : ℤ, g k := by
    calc _ = ∑' m : ℤ, g ((n:ℤ)+m) := by
           apply tsum_congr; intro m
           simp only [g, f, add_sub_cancel_left]
         _ = _ := (Equiv.addLeft (n:ℤ)).tsum_eq g
  rw [hrect, hshift]
  exact hg'.2.trans (by simpa only [hg] using bound)


/-- Poisson summation for the odd row with the centering shift. -/
theorem approximation (r n : ℕ) (hr : 2 ≤ r) :
    (fun t ↦ oddRow r n t - modes r n (t+1/2)) =O[𝓝 0] (fun t : ℝ ↦ t^r) := by
  obtain ⟨C,hC⟩ := oddRow_error r n hr
  apply Asymptotics.IsBigO.of_bound C
  have h : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1/2 :=
    (continuous_abs.continuousAt (x := (0:ℝ))).eventually_le_const (by norm_num)
  filter_upwards [h] with t ht
  have hd : r-1+1 = r := by omega
  have hs : Summable fun m : ℤ ↦ 𝓕 (density (r-1) n (t+1/2)) m := by
    simpa only [transform, hd] using (hC t ht).1
  rw [← poisson r n hr (t+1/2) hs]
  simpa only [transform, hd, Real.norm_eq_abs, abs_pow] using (hC t ht).2

end
end BinomialPowerSums.SignedFreedom.Odd
