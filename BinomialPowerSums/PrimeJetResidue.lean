import BinomialPowerSums.CompanionJetsCriterion

/-! # Laurent derivatives have zero residue

Clear negative powers with a monomial, then compare the coefficient
of that degree in the power series ring.
-/

namespace BinomialPowerSums.PrimeJet

open PowerSeries CompanionJets RelativePeriodAlgebra
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

abbrev emb := algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)

theorem emb_injective : Function.Injective emb :=
  IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ)

attribute [local instance 2000] Ring.toIntAlgebra

local instance : IsScalarTower ℤ (PowerSeries ℂ) (LaurentSeries ℂ) where
  smul_assoc z x y := by
    rw [Algebra.smul_def, Algebra.smul_def x, map_zsmul, smul_mul_assoc]

local instance : Algebra.FormallyEtale (PowerSeries ℂ) (LaurentSeries ℂ) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (PowerSeries ℂ))

theorem deriv_emb (s : ℂ⟦X⟧) :
    laurentD (emb s) = emb (derivative ℂ s) :=
  liftEtale_algebraMap (LaurentSeries ℂ) ((derivative ℂ).restrictScalars ℤ) s

private theorem euler_pole (r : LaurentSeries ℂ) (m : ℕ) :
    emb X * laurentD (r * emb X ^ m) - m • (r * emb X ^ m) =
      emb X ^ m * (emb X * laurentD r) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [laurentD.leibniz, laurentD.leibniz_pow, deriv_emb, derivative_X, map_one,
      Nat.succ_sub_one]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_succ, pow_succ]
    ring

theorem zero_residue (r : LaurentSeries ℂ) (s : ℂ⟦X⟧) (h : emb X * laurentD r = emb s) :
    constantCoeff s = 0 := by
  obtain ⟨⟨g, _, m, rfl⟩, hg⟩ := IsLocalization.surj (Submonoid.powers (X : ℂ⟦X⟧)) r
  change r * emb (X ^ m) = emb g at hg
  rw [map_pow] at hg
  have he := euler_pole r m
  rw [hg, deriv_emb, h] at he
  have he' : X * derivative ℂ g - m • g = X^m * s := by
    apply emb_injective
    rw [map_sub, map_nsmul, map_mul, map_mul, map_pow]
    exact he
  have hc : coeff m (X^m * s) = constantCoeff s := by
    simpa only [zero_add, coeff_zero_eq_constantCoeff_apply] using coeff_X_pow_mul s m 0
  rw [← hc, ← he', map_sub, map_nsmul]
  cases m with
  | zero => rw [coeff_zero_X_mul, zero_smul, sub_zero]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative, nsmul_eq_mul, Nat.cast_succ, mul_comm, sub_self]

theorem no_primitive (s : ℂ⟦X⟧) (hs : constantCoeff s ≠ 0) (r : LaurentSeries ℂ) :
    emb X * laurentD r * emb s ≠ 1 := by
  intro he
  have h : emb X * laurentD r = emb s⁻¹ := by
    calc
      _ = emb X * laurentD r * (emb s * emb s⁻¹) := by
        rw [← map_mul, PowerSeries.mul_inv_cancel s hs, map_one, mul_one]
      _ = _ := by rw [← mul_assoc, he, one_mul]
  exact inv_ne_zero hs ((constantCoeff_inv s).symm.trans (zero_residue r _ h))

end
end BinomialPowerSums.PrimeJet
