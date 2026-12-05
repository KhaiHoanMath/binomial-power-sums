import BinomialPowerSums.CentralBinomialGeometry

/-! # Coefficients of the Laurent connection

The derivation obtained by extending formal power-series differentiation to the
fraction field agrees with Laurent differentiation at every integer index.
-/

namespace BinomialPowerSums.CentralBinomialGeometry

open scoped PowerSeries LaurentSeries HahnSeries
open RelativePeriodAlgebra
attribute [local instance 2500] modRatExpansion
noncomputable section

private theorem coeff_laurentDerivative (f : Expansion) (n : ℤ) :
    (LaurentSeries.derivative ℚ f).coeff n = ((n : ℚ) + 1) * f.coeff (n+1) := by
  simp [zsmul_eq_mul]

private theorem laurentDerivative_coe (g : ℚ⟦X⟧) :
    LaurentSeries.derivative ℚ (g : Expansion) =
      ((PowerSeries.derivative ℚ g : ℚ⟦X⟧) : Expansion) := by
  ext n
  rw [coeff_laurentDerivative]
  cases n with
  | ofNat k =>
    change ((k : ℚ) + 1) * (g : Expansion).coeff ((k+1 : ℕ) : ℤ) =
      ((PowerSeries.derivative ℚ g : ℚ⟦X⟧) : Expansion).coeff (k : ℤ)
    rw [LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_derivative, mul_comm]
  | negSucc k =>
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, if_pos (Int.negSucc_lt_zero _)]
    cases k with
    | zero => norm_num
    | succ k =>
      rw [if_pos (by omega)]
      exact mul_zero _

private theorem laurentDerivative_mul_X (f : Expansion) :
    LaurentSeries.derivative ℚ (f * HahnSeries.single 1 1) =
      LaurentSeries.derivative ℚ f * HahnSeries.single 1 1 + f := by
  ext n
  simp only [coeff_laurentDerivative, HahnSeries.coeff_add, HahnSeries.coeff_mul_single, mul_one,
    add_sub_cancel_right, sub_add_cancel, Int.cast_sub, Int.cast_one]
  ring

/-- The lift of the power-series derivation to the fraction field is the
coefficientwise derivative on all Laurent series. -/
theorem expansionDerivative_eq_laurentDerivative (f : Expansion) :
    expansionDerivative f = LaurentSeries.derivative ℚ f := by
  let φ := algebraMap ℚ⟦X⟧ Expansion
  let X := φ PowerSeries.X
  have hcoe (g : ℚ⟦X⟧) : expansionDerivative (φ g) = φ (PowerSeries.derivative ℚ g) := by
    change expansionDerivative (algebraMap ℚ⟦X⟧ Expansion g) =
      algebraMap ℚ⟦X⟧ Expansion (PowerSeries.derivative ℚ g)
    rw [expansionDerivative, liftEtale_algebraMap]
  have hX : X = HahnSeries.single 1 1 := PowerSeries.coe_X
  have hDX : expansionDerivative X = 1 := by rw [show X = φ PowerSeries.X by rfl, hcoe,
    PowerSeries.derivative_X, map_one]
  have hX0 : X ≠ 0 := by rw [hX]; simp
  have strip (u : Expansion)
      (hu : expansionDerivative (u*X) = LaurentSeries.derivative ℚ (u*X)) :
      expansionDerivative u = LaurentSeries.derivative ℚ u := by
    rw [Derivation.leibniz, hDX, smul_eq_mul, smul_eq_mul, mul_one,
      hX, laurentDerivative_mul_X] at hu
    apply mul_right_cancel₀ hX0
    rw [hX]
    linear_combination hu
  obtain ⟨g, k, hg⟩ : ∃ (g : ℚ⟦X⟧) (k : ℕ), f * X^k = φ g := by
    let p := IsLocalization.Away.sec (PowerSeries.X : ℚ⟦X⟧) f
    exact ⟨p.1, p.2, by simpa only [p, φ, X, map_pow] using
      IsLocalization.Away.sec_spec (PowerSeries.X : ℚ⟦X⟧) f⟩
  have hp : expansionDerivative (f*X^k) = LaurentSeries.derivative ℚ (f*X^k) := by
    rw [hg, hcoe]
    exact (laurentDerivative_coe g).symm
  clear hg
  induction k with
  | zero => simpa using hp
  | succ k ih => exact ih (strip _ (by simpa only [pow_succ, mul_assoc] using hp))

/-- At degree `n`, the Laurent connection takes the coefficient of degree
`n+1` multiplied by `n+1`, including at the boundary of the principal part. -/
theorem coeff_expansionDerivative (f : Expansion) (n : ℤ) :
    (expansionDerivative f).coeff n = ((n : ℚ) + 1) * f.coeff (n+1) := by
  rw [expansionDerivative_eq_laurentDerivative, coeff_laurentDerivative]

end
end BinomialPowerSums.CentralBinomialGeometry
