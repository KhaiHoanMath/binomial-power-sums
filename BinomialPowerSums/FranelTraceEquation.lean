import BinomialPowerSums.AperyConstants
import BinomialPowerSums.SecondaryFranel

/-! # The self-adjoint cubic Franel equation and uniqueness at the origin -/

namespace BinomialPowerSums.Franel

open PowerSeries
noncomputable section

/-- The generating series for the cubes of the binomial coefficients summed
across successive rows. -/
def primarySeries : PowerSeries ℚ := mk fun n ↦ (ordinary 3 n : ℚ)

/-- The second solution of Franel's recurrence with initial values 0 and 1. -/
def secondarySeries : PowerSeries ℚ := mk secondary

/-- The two finite singular factors of Franel's differential equation. -/
def parameterPolynomial : PowerSeries ℚ := (1 + X) * (1 - 8 * X)

local notation "D" => PowerSeries.derivative ℚ

private theorem self_adjoint_of_step (u : ℕ → ℚ)
    (hu : ∀ n : ℕ, ((n : ℚ)+2)^2 * u (n+2) =
      (7*(n : ℚ)^2+21*n+16)*u (n+1) + 8*((n : ℚ)+1)^2*u n) :
    D (X * parameterPolynomial * D (mk u)) =
      (2 + 8 * X) * mk u + C (u 1 - 2*u 0) := by
  let f := mk u
  have hP : X * parameterPolynomial * D f =
      AperyConstants.euler f - X * (C 7 * AperyConstants.euler f) -
        X * (X * (C 8 * AperyConstants.euler f)) := by
    simp only [parameterPolynomial, AperyConstants.euler, map_ofNat]
    ring
  have hQ : (2 + 8*X) * f = C 2 * f + X*(C 8*f) := by
    simp only [map_ofNat]
    ring
  change D (X * parameterPolynomial * D f) = (2 + 8 * X) * f + C _
  rw [hP, hQ]
  ext n
  cases n with
  | zero =>
    simp only [coeff_derivative, map_add, map_sub, coeff_succ_X_mul, coeff_zero_X_mul,
      coeff_C_mul, coeff_C, AperyConstants.coeff_euler, f, coeff_mk]
    norm_num
  | succ n =>
    simp only [coeff_derivative, map_add, map_sub, coeff_succ_X_mul, coeff_C_mul,
      coeff_C, AperyConstants.coeff_euler, f, coeff_mk, Nat.cast_succ,
      Nat.succ_ne_zero, if_false]
    linear_combination hu n

/-- Self-adjoint form of the homogeneous equation for the ordinary series. -/
theorem primary_self_adjoint : D (X * parameterPolynomial * D primarySeries) =
    (2 + 8 * X) * primarySeries := by
  have h (n : ℕ) : ((n : ℚ)+2)^2 * (ordinary 3 (n+2) : ℚ) =
      (7*(n : ℚ)^2+21*n+16)*(ordinary 3 (n+1) : ℚ) + 8*((n : ℚ)+1)^2*(ordinary 3 n : ℚ) := by
    exact_mod_cast ordinary_three_step n
  simpa [primarySeries] using self_adjoint_of_step (fun n ↦ (ordinary 3 n : ℚ)) h

/-- The nonzero initial discrepancy contributes the constant term 1. -/
theorem secondary_self_adjoint : D (X * parameterPolynomial * D secondarySeries) =
    (2 + 8 * X) * secondarySeries + 1 := by
  simpa [secondarySeries] using self_adjoint_of_step secondary secondary_step

private theorem coeff_product_at_first (A B : PowerSeries ℚ) (n : ℕ)
    (h : ∀ j < n, coeff j B = 0) :
    coeff n (A*B) = coeff 0 A * coeff n B := by
  rw [coeff_mul, Finset.sum_eq_single (0,n)]
  · intro p hp hne
    have hs := Finset.mem_antidiagonal.mp hp
    have hlt : p.2 < n := by
      by_contra! hge
      exact hne (Prod.ext (by omega) (by omega))
    simp [h p.2 hlt]
  · simp

/-- A homogeneous self-adjoint formal equation with a simple zero of the
leading coefficient has at most one solution with prescribed constant term.
Here the prescribed term is zero. -/
theorem self_adjoint_zero_of_constant_zero (K R W : PowerSeries ℚ)
    (hK : constantCoeff K = 0) (hk : coeff 1 K ≠ 0) (hw : constantCoeff W = 0)
    (heq : D (K * D W) = R * W) : W = 0 := by
  obtain ⟨B,rfl⟩ := X_dvd_iff.mpr hK
  have hb : coeff 0 B ≠ 0 := by simpa only [coeff_succ_X_mul] using hk
  have hall (m : ℕ) : coeff m W = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero => exact (coeff_zero_eq_constantCoeff_apply _).trans hw
      | succ n =>
        have hl : ∀ j < n, coeff j (D W) = 0 := by
          intro j hj
          rw [coeff_derivative,ih (j+1) (by omega),zero_mul]
        have hr : coeff n (R*W) = 0 := by
          rw [coeff_product_at_first R W n (fun j hj ↦ ih j (by omega)), ih n (by omega), mul_zero]
        have hrow := congrArg (coeff n) heq
        rw [mul_assoc, coeff_derivative, coeff_succ_X_mul,
          coeff_product_at_first B (D W) n hl, coeff_derivative, hr] at hrow
        have hn : (n : ℚ)+1 ≠ 0 := by positivity
        have hterm := (mul_eq_zero.mp hrow).resolve_right hn
        have hder := (mul_eq_zero.mp hterm).resolve_left hb
        exact (mul_eq_zero.mp hder).resolve_right hn
  ext m
  rw [hall, map_zero]

end
end BinomialPowerSums.Franel
