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

section
variable {F : Type*} [Field F]

private theorem coeff_laurentDerivative (f : LaurentSeries F) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = ((n : F) + 1) * f.coeff (n+1) := by
  simp [zsmul_eq_mul]

private theorem laurentDerivative_coe (g : F⟦X⟧) :
    LaurentSeries.derivative F (g : LaurentSeries F) =
      ((PowerSeries.derivative F g : F⟦X⟧) : LaurentSeries F) := by
  ext n
  rw [coeff_laurentDerivative]
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    change ((k : F) + 1) * (g : LaurentSeries F).coeff ((k+1 : ℕ) : ℤ) =
      ((PowerSeries.derivative F g : F⟦X⟧) : LaurentSeries F).coeff (k : ℤ)
    rw [LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_derivative, mul_comm]
  | negSucc k =>
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, if_pos (Int.negSucc_lt_zero _)]
    cases k with
    | zero => norm_num
    | succ k =>
      rw [if_pos (by omega)]
      exact mul_zero _

private theorem laurentDerivative_mul_X (f : LaurentSeries F) :
    LaurentSeries.derivative F (f * HahnSeries.single 1 1) =
      LaurentSeries.derivative F f * HahnSeries.single 1 1 + f := by
  ext n
  simp only [coeff_laurentDerivative, HahnSeries.coeff_add, HahnSeries.coeff_mul_single, mul_one,
    add_sub_cancel_right, sub_add_cancel, Int.cast_sub, Int.cast_one]
  ring

/-- The lift of the power-series derivation to the fraction field is the
coefficientwise derivative on all Laurent series. -/
theorem eq_laurentDerivative_of_powerSeries
    {R : Type*} [CommRing R] [Algebra R (LaurentSeries F)]
    (D : Derivation R (LaurentSeries F) (LaurentSeries F))
    (hcoe : ∀ g : F⟦X⟧, D (g : LaurentSeries F) = ((PowerSeries.derivative F g : F⟦X⟧) : LaurentSeries F))
    (f : LaurentSeries F) :
    D f = LaurentSeries.derivative F f := by
  let φ := algebraMap F⟦X⟧ (LaurentSeries F)
  let X := φ PowerSeries.X
  have hX : X = HahnSeries.single 1 1 := PowerSeries.coe_X
  have hDX : D X = 1 := by rw [show X = (PowerSeries.X : F⟦X⟧) by rfl, hcoe,
    PowerSeries.derivative_X, map_one]
  have hX0 : X ≠ 0 := by rw [hX]; simp
  have strip (u : LaurentSeries F)
      (hu : D (u*X) = LaurentSeries.derivative F (u*X)) :
      D u = LaurentSeries.derivative F u := by
    rw [Derivation.leibniz, hDX, smul_eq_mul, smul_eq_mul, mul_one,
      hX, laurentDerivative_mul_X] at hu
    apply mul_right_cancel₀ hX0
    rw [hX]
    linear_combination hu
  obtain ⟨g, k, hg⟩ : ∃ (g : F⟦X⟧) (k : ℕ), f * X^k = φ g := by
    let p := IsLocalization.Away.sec (PowerSeries.X : F⟦X⟧) f
    exact ⟨p.1, p.2, by simpa only [p, φ, X, map_pow] using
      IsLocalization.Away.sec_spec (PowerSeries.X : F⟦X⟧) f⟩
  have hp : D (f*X^k) = LaurentSeries.derivative F (f*X^k) := by
    rw [hg]
    change D (g : LaurentSeries F) = _
    rw [hcoe]
    exact (laurentDerivative_coe g).symm
  clear hg
  induction k with
  | zero => simpa using hp
  | succ k ih => exact ih (strip _ (by simpa only [pow_succ, mul_assoc] using hp))

end

theorem expansionDerivative_eq_laurentDerivative (f : Expansion) :
    expansionDerivative f = LaurentSeries.derivative ℚ f := by
  apply eq_laurentDerivative_of_powerSeries expansionDerivative
  intro g
  change expansionDerivative (algebraMap ℚ⟦X⟧ Expansion g) = _
  rw [expansionDerivative, liftEtale_algebraMap]
  rfl

/-- At degree `n`, the Laurent connection takes the coefficient of degree
`n+1` multiplied by `n+1`, including at the boundary of the principal part. -/
theorem coeff_expansionDerivative (f : Expansion) (n : ℤ) :
    (expansionDerivative f).coeff n = ((n : ℚ) + 1) * f.coeff (n+1) := by
  rw [expansionDerivative_eq_laurentDerivative, coeff_laurentDerivative]

end
end BinomialPowerSums.CentralBinomialGeometry
