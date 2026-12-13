import BinomialPowerSums.PrimeJetResidue

/-! # A regularity criterion for first-order Laurent equations

A negative leading power would force a nonzero indicial root. When
the coefficient multiplying the unknown has zero constant term and
the Euler derivative has a unit coefficient, no such pole can occur.
-/

namespace BinomialPowerSums.QuarticJet

open PrimeJet CompanionJets PowerSeries
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra

private theorem euler_shift (y : LaurentSeries ℂ) (m : ℕ) :
    emb X * laurentD (y * emb X ^ m) - m • (y * emb X ^ m) =
      emb X ^ m * (emb X * laurentD y) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [laurentD.leibniz, laurentD.leibniz_pow, deriv_emb, derivative_X, map_one,
      Nat.succ_sub_one]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_succ, pow_succ]
    ring

private theorem regular {P A B : ℂ⟦X⟧} (hp : constantCoeff P ≠ 0) (ha : constantCoeff A = 0)
    {y : LaurentSeries ℂ} (he : emb P * (emb X * laurentD y) = emb A * y + emb B) :
    ∃ g : ℂ⟦X⟧, y = emb g := by
  obtain ⟨⟨g, _, m, rfl⟩, hg⟩ := IsLocalization.surj (Submonoid.powers (X : ℂ⟦X⟧)) y
  change y * emb (X ^ m) = emb g at hg
  rw [map_pow] at hg
  induction m generalizing g with
  | zero => exact ⟨g,by simpa using hg⟩
  | succ m ih =>
    have h : P * (X * derivative ℂ g - (m+1) • g) = A * g + X^(m+1) * B := by
      apply emb_injective
      rw [map_mul, map_sub, map_mul, map_nsmul, ← deriv_emb, ← hg, euler_shift,
        map_add, map_mul, ← hg, map_mul, map_pow, mul_left_comm, he]
      ring
    have h0 := congrArg constantCoeff h
    simp [ha, nsmul_eq_mul, hp] at h0
    have hz : constantCoeff g = 0 := by
      by_contra hn
      simp [hn, show (m : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero m] at h0
    obtain ⟨q,hq⟩ := X_dvd_iff.mpr hz
    apply ih q
    apply mul_right_cancel₀ ((map_ne_zero_iff _ emb_injective).mpr X_ne_zero)
    rw [pow_succ, ← mul_assoc, hq, map_mul, mul_comm (emb X)] at hg
    exact hg

theorem linear_residue {P A B : ℂ⟦X⟧} (hp : constantCoeff P ≠ 0) (ha : constantCoeff A = 0)
    {y : LaurentSeries ℂ} (he : emb P * (emb X * laurentD y) = emb A * y + emb B) :
    constantCoeff B = 0 := by
  obtain ⟨g,rfl⟩ := regular hp ha he
  rw [deriv_emb, ← map_mul, ← map_mul, ← map_mul, ← map_add] at he
  have hc := congrArg constantCoeff (emb_injective he)
  simpa [ha] using hc.symm

theorem laurent_constant {y : LaurentSeries ℂ} (he : emb X * laurentD y = 0) :
    ∃ c : RatFunc ℂ, y = (c : LaurentSeries ℂ) := by
  obtain ⟨g,rfl⟩ := regular (P := 1) (A := 0) (B := 0) (y := y) (by simp) (by simp)
    (by rw [he]; simp)
  have hd : derivative ℂ g = 0 := by
    rw [deriv_emb] at he
    exact (map_eq_zero_iff _ emb_injective).mp
      ((mul_eq_zero.mp he).resolve_left ((map_ne_zero_iff _ emb_injective).mpr X_ne_zero))
  refine ⟨((Polynomial.C (constantCoeff g) : Polynomial ℂ) : RatFunc ℂ),?_⟩
  rw [← RatFunc.coe_coe, Polynomial.coe_C]
  apply congrArg emb
  exact derivative.ext (by rw [hd,derivative_C]) (by simp)

end
end BinomialPowerSums.QuarticJet
