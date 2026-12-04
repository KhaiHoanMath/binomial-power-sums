import BinomialPowerSums.FourierBeta
import Mathlib.Analysis.PSeries

/-! # Uniform bounds outside the finite deformed row -/

namespace BinomialPowerSums.FourierBeta

open Complex Finset Filter Topology Asymptotics

noncomputable section

/-- A bound uniform in the real deformation, retaining one power of the
distance to the nearest integer node of the finite binomial row. -/
theorem kernel_outside_bound (N : ℕ) (k : ℤ) (t d : ℝ) (ht : |t| ≤ 1/2)
    (hd : 1 ≤ d) (hgap : ∀ j ≤ N, d ≤ |(k:ℝ)-j|) :
    ‖kernel N k t‖ ≤ ((2:ℝ)^(N+1)*N.factorial) * |t| / d := by
  have hD : (d/2)^(N+1) ≤ ‖divisor N k t‖ := by
    rw [divisor, Complex.norm_prod]
    have hh (j : ℕ) (hj : j ∈ range (N+1)) : d/2 ≤ ‖(t:ℂ)-k+j‖ := by
      rw [show (t:ℂ)-k+j = ((t-k+j:ℝ):ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
      have h := abs_sub (t:ℝ) (t-k+j)
      rw [show t-(t-k+j) = (k:ℝ)-j by ring] at h
      linarith [hgap j (mem_range_succ_iff.mp hj)]
    simpa only [prod_const, card_range] using prod_le_prod (s := range (N+1)) (fun _ _ ↦ by positivity : ∀ j ∈ range (N+1), 0 ≤ d/2) hh
  have hs : ‖kernel N k t‖ * ‖divisor N k t‖ ≤ |t| * N.factorial := by
    have h := congrArg norm (kernel_mul_divisor N k t)
    rw [norm_mul] at h
    rw [h]
    simp only [norm_mul, norm_div, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_natCast]
    have hsin := Real.abs_sin_le_abs (x := Real.pi*t)
    rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
    gcongr
    exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  have hpow : d ≤ d^(N+1) := by simpa using (pow_le_pow_right₀ hd (show 1 ≤ N+1 by omega))
  have H := (mul_le_mul_of_nonneg_left hD (norm_nonneg _)).trans hs
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at H
  apply (le_div_iff₀ (by linarith : 0 < d)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hpow (norm_nonneg (kernel N k t))]

private theorem kernel_tail_pointwise (N r m : ℕ) (t : ℝ) (ht : |t| ≤ 1/2) :
    let d := (m:ℝ)+1
    let A := (2:ℝ)^(N+1)*N.factorial
    ‖kernel N (-(m+1:ℕ):ℤ) t ^ r‖ ≤ (A*|t|)^r / d^r ∧
      ‖kernel N ((N+m+1:ℕ):ℤ) t ^ r‖ ≤ (A*|t|)^r / d^r := by
  have hd : 1 ≤ (m:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hL := kernel_outside_bound N (-(m+1:ℕ):ℤ) t _ ht hd (fun j hj ↦ by
    push_cast; rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) j])]
    linarith [Nat.cast_nonneg (α := ℝ) j])
  have hR := kernel_outside_bound N ((N+m+1:ℕ):ℤ) t _ ht hd (fun j hj ↦ by
    have : (j:ℝ) ≤ N := by exact_mod_cast hj
    push_cast; rw [abs_of_nonneg (by linarith)]
    linarith)
  simpa only [norm_pow, ← div_pow] using
    And.intro (pow_le_pow_left₀ (norm_nonneg _) hL r) (pow_le_pow_left₀ (norm_nonneg _) hR r)

/-- The two bilateral tails of the deformed row have total absolute size
`O(|t|^r)`, uniformly near zero. Signs may be inserted without
affecting the estimate. -/
theorem kernel_tail_norm_sum (N r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, ∀ t : ℝ, |t| ≤ 1/2 →
      let terms := fun m : ℕ ↦ ‖kernel N (-(m+1:ℕ):ℤ) t ^ r‖ + ‖kernel N ((N+m+1:ℕ):ℤ) t ^ r‖
      Summable terms ∧ (∑' m, terms m) ≤ C * |t|^r := by
  let A := (2:ℝ)^(N+1)*N.factorial
  let f := fun m : ℕ ↦ 1/((m:ℝ)+1)^r
  have hs : Summable f := by
    have h := (Real.summable_one_div_nat_pow.mpr (by omega : 1 < r))
    simpa [f] using (summable_nat_add_iff 1).mpr h
  refine ⟨2*A^r*(∑' m, f m),fun t ht ↦ ?_⟩
  let T := fun m : ℕ ↦ ‖kernel N (-(m+1:ℕ):ℤ) t ^ r‖ + ‖kernel N ((N+m+1:ℕ):ℤ) t ^ r‖
  have hsum := hs.mul_left (2*(A*|t|)^r)
  have hh (m : ℕ) : T m ≤ 2*(A*|t|)^r * f m := by
    have H := kernel_tail_pointwise N r m t ht
    change _ ≤ (2*(A*|t|)^r) * (1/((m:ℝ)+1)^r)
    change _ ≤ (A*|t|)^r/((m:ℝ)+1)^r ∧ _ ≤ (A*|t|)^r/((m:ℝ)+1)^r at H
    rw [mul_one_div, mul_div_assoc]
    exact (add_le_add H.1 H.2).trans_eq (by ring)
  have hT := Summable.of_nonneg_of_le (fun m ↦ (by dsimp [T]; positivity : 0 ≤ T m)) hh hsum
  refine ⟨hT,(hT.tsum_le_tsum hh hsum).trans_eq ?_⟩
  rw [tsum_mul_left, mul_pow]
  ring

end
end BinomialPowerSums.FourierBeta
