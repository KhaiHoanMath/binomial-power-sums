import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# The rational factors in the Apéry constants

The manuscript defines `φᵣⱼ` and `βᵣⱼ` by extracting coefficients from
`(x/sin x)^r` and `cos x (x/sin x)^r` respectively. Here these definitions
are taken literally in `ℚ⟦X⟧`. The formal derivative relates the two sets of
coefficients. This calculation is independent of the analytic convergence of
the companion ratios.
-/

namespace BinomialPowerSums.AperyConstants

open PowerSeries

noncomputable section

/-- Taylor series of `sin x / x` over the rationals. -/
def sinc : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 = 0 then (-1 : ℚ) ^ (n / 2) / (n+1).factorial else 0

/-- Taylor series of `cos x` over the rationals. -/
def cosine : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 = 0 then (-1 : ℚ) ^ (n / 2) / n.factorial else 0

/-- The Euler derivation `X d/dX`. -/
def euler (f : PowerSeries ℚ) : PowerSeries ℚ := X * PowerSeries.derivative ℚ f

theorem coeff_euler (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (euler f) = n * PowerSeries.coeff n f := by
  cases n with
  | zero => simp [euler, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp [euler, PowerSeries.coeff_derivative, mul_comm]

@[simp] theorem constantCoeff_sinc : PowerSeries.constantCoeff sinc = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  norm_num [sinc]

@[simp] theorem constantCoeff_cosine : PowerSeries.constantCoeff cosine = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  norm_num [cosine]

/-- The coefficientwise identity `cos x = (sin x / x) + x (sin x / x)'`. -/
theorem cosine_eq : cosine = sinc + euler sinc := by
  ext n
  simp only [map_add, coeff_euler, cosine, sinc, PowerSeries.coeff_mk]
  split_ifs with hn
  · rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    have hnp : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring
  · ring

/-- Coefficient of degree `2j` in `(x / sin x)^r`. -/
def phi (r j : ℕ) : ℚ := PowerSeries.coeff (2*j) (sinc⁻¹ ^ r)

/-- Coefficient of degree `2j` in `cos x (x / sin x)^r`. -/
def beta (r j : ℕ) : ℚ := PowerSeries.coeff (2*j) (cosine * sinc⁻¹ ^ r)

@[simp] theorem phi_zero (r : ℕ) : phi r 0 = 1 := by
  simp [phi, PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp] theorem beta_zero (r : ℕ) : beta r 0 = 1 := by
  simp [beta, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem cosine_mul_inv_pow (k : ℕ) :
    PowerSeries.C (k+1 : ℚ) * (cosine * sinc⁻¹ ^ (k+2)) =
      PowerSeries.C (k+1 : ℚ) * sinc⁻¹ ^ (k+1) - euler (sinc⁻¹ ^ (k+1)) := by
  have hcancel : sinc * sinc⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel sinc (by simp)
  have h₁ : sinc * sinc⁻¹ ^ (k+2) = sinc⁻¹ ^ (k+1) := by
    calc
      _ = (sinc * sinc⁻¹) * sinc⁻¹ ^ (k+1) := by rw [pow_succ _ (k+1)]; ring
      _ = _ := by simp [hcancel]
  rw [cosine_eq, add_mul, h₁]
  unfold euler
  rw [PowerSeries.derivative_pow, PowerSeries.derivative_inv']
  simp [euler, pow_succ]
  <;> ring

/-- The coefficient identity for the alternating Apéry constant, before division.
With `r = k+2`, its factor is `r-1-2j`. -/
theorem beta_relation (k j : ℕ) :
    (k+1 : ℚ) * beta (k+2) j = ((k+1 : ℚ) - 2*j) * phi (k+1) j := by
  have h := congrArg (PowerSeries.coeff (2*j)) (cosine_mul_inv_pow k)
  simp only [PowerSeries.coeff_C_mul, map_sub, coeff_euler] at h
  push_cast at h
  change (k+1 : ℚ) * PowerSeries.coeff (2*j) (cosine * sinc⁻¹ ^ (k+2)) = _
  rw [h]
  unfold phi
  ring

/-- The full rational factor in the manuscript's alternating limit formula. -/
theorem beta_eq (k j : ℕ) :
    beta (k+2) j = ((k+1 : ℚ) - 2*j) / (k+1) * phi (k+1) j := by
  have h := beta_relation k j
  have hk : (k+1 : ℚ) ≠ 0 := by positivity
  field_simp
  linarith

/-- At the extra index for odd exponents the alternating Taylor coefficient
vanishes. -/
theorem beta_odd_boundary (j : ℕ) (hj : 0 < j) : beta (2*j+1) j = 0 := by
  have h := beta_eq (2*j-1) j
  have h₁ : 2*j-1+2 = 2*j+1 := by omega
  have h₂ : ((2*j-1 : ℕ) : ℚ) + 1 = 2*(j : ℚ) := by
    exact_mod_cast (show 2*j-1+1 = 2*j by omega)
  rw [h₁, h₂] at h
  simpa using h

end

end BinomialPowerSums.AperyConstants
