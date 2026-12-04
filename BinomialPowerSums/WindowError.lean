import BinomialPowerSums.PrimeWindows

/-! # Square-root error in the two prime windows -/

namespace BinomialPowerSums

open Filter Topology Asymptotics

/-- The two primorial bounds recover the square-root error in the alternating
growth law. The higher prime powers enter through Chebyshev's bound for
the difference of his two functions. -/
theorem estimate_of_two_windows (D : ℕ → ℕ) (q K B : ℕ) (hq : 0 < q) (hB : 0 < B)
    (hD : ∀ n, 0 < D n)
    (lower : ∀ᶠ n in atTop, primorial n * primorial (2*n)^(q-1) ≤ D n * primorial K^q)
    (upper : ∀ᶠ n in atTop, D n * primorial (2*n) ≤ B*Nat.lcmUpto (2*n)^q * primorial n) :
    (fun n : ℕ ↦ Real.log (D n) - (((q:ℝ)-1)*Chebyshev.theta ((2*n : ℕ):ℝ) +
      Chebyshev.theta (n:ℝ))) =O[atTop] (fun n : ℕ ↦ Real.sqrt (n:ℝ)) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let H : ℝ := Real.log B + q * Real.log (primorial K)
  let A : ℝ := (q:ℝ) * max C 0 * Real.sqrt 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h₁ : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have h₂ : 0 ≤ (q:ℝ)*Real.log (primorial K) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast primorial_pos K))
  have hH : 0 ≤ H := add_nonneg h₁ h₂
  refine isBigO_iff.mpr ⟨H+A, ?_⟩
  filter_upwards [lower, upper, eventually_gt_atTop (0:ℕ)] with n hl hu hn
  have hn' : 1 ≤ Real.sqrt (n:ℝ) := by
    simpa using (Real.sqrt_le_sqrt (by exact_mod_cast hn : (1:ℝ) ≤ (n:ℝ)))
  have hd := hD n
  have hP := primorial_pos (2*n)
  have hL := Nat.lcmUpto_pos (2*n)
  have hlo : Real.log ((primorial n : ℝ)*(primorial (2*n) : ℝ)^(q-1)) ≤
      Real.log ((D n:ℝ)*(primorial K:ℝ)^q) := by
    apply Real.log_le_log (mul_pos (by exact_mod_cast primorial_pos n) (by positivity))
    exact_mod_cast hl
  rw [Real.log_mul (by exact_mod_cast primorial_ne_zero n) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (pow_ne_zero _ (by exact_mod_cast primorial_ne_zero K)),
    Real.log_pow, Nat.cast_sub hq, Nat.cast_one] at hlo
  have hhi : Real.log ((D n : ℝ)*(primorial (2*n) : ℝ)) ≤
      Real.log (((B : ℝ)*(Nat.lcmUpto (2*n) : ℝ)^q)*(primorial n : ℝ)) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hu
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by exact_mod_cast primorial_ne_zero n), Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hhi
  have herr := (hC ((2*n : ℕ):ℝ)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _))
  rw [Chebyshev.psi_eq_log_lcmUpto, Chebyshev.theta_eq_log_primorial, Nat.floor_natCast,
    Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at herr
  have hbound := mul_le_mul_of_nonneg_left herr (show (0:ℝ) ≤ q by positivity)
  have hHs : H ≤ H*Real.sqrt n := le_mul_of_one_le_right hH hn'
  have hAs : 0 ≤ A*Real.sqrt n := mul_nonneg hA (Real.sqrt_nonneg _)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, abs_le]
  dsimp [H, A] at hHs hAs ⊢
  constructor <;> linarith

end BinomialPowerSums
