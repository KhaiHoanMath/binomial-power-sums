import BinomialPowerSums.CofactorRecurrence
import BinomialPowerSums.CofactorPrimitive

/-! # The upper bounds for the primitive degree in Theorem A.3

The common factors removed in the signed minor argument need not exhaust
the polynomial gcd. The inequalities below apply to the primitive row
itself. No equality with its degree is assumed.
-/

namespace BinomialPowerSums.Cofactor
open Polynomial Finset Filter RationalCertificate

theorem ordinary_primitive_degree {r m : ℕ} (hr : 0 < r) (hm : m = (r+1)/2)
    (p : Fin (m+1) → ℚ[X]) (hp : univ.gcd p = 1)
    (h : ∀ᶠ v : ℕ in atTop, ∑ i, (p i).eval (v:ℚ) * (ordinary r (v+i.val):ℚ) = 0) :
    (rowDegree p:ℤ) ≤ degreeAfterCancellation r 1 m := by
  subst m
  obtain ⟨w,hw⟩ := ordinary_degree_witness r hr
  rw [← hw.degree]
  exact_mod_cast ordinary_primitive_le hr rfl p w hp ⟨0,hw.first⟩ h
    ((holds_ordinary _).mp hw.recurrence)

theorem alternating_primitive_degree {r m : ℕ} (hr : 2 ≤ r) (hm : m = r/2)
    (p : Fin (m+1) → ℚ[X]) (hp : univ.gcd p = 1)
    (h : ∀ᶠ v : ℕ in atTop, ∑ i, (-1:ℚ)^i.val * (p i).eval (2*(v:ℚ)) *
      (alternating r (v+i.val):ℚ) = 0) :
    (rowDegree p:ℤ) ≤ degreeAfterCancellation r 2 m := by
  subst m
  obtain ⟨w,hw⟩ := alternating_degree_witness r hr
  rw [← hw.degree]
  exact_mod_cast alternating_primitive_le hr rfl p w hp ⟨0,hw.first⟩ h
    ((holds_alternating _).mp hw.recurrence)

/-- Ordinary even exponents. The bound is (m³-m)/3+1. -/
theorem bostan_even {m : ℕ} (hm : 0 < m) (p : Fin (m+1) → ℚ[X]) (hp : univ.gcd p = 1)
    (h : ∀ᶠ v : ℕ in atTop, ∑ i, (p i).eval (v:ℚ) * (ordinary (2*m) (v+i.val):ℚ) = 0) :
    3 * (rowDegree p:ℤ) ≤ (m:ℤ)^3 - m + 3 := by
  rw [← degree_ordinary_even]
  exact mul_le_mul_of_nonneg_left (ordinary_primitive_degree (by omega) (by omega) p hp h)
    (by norm_num)

/-- Ordinary odd exponents, including the parity correction. -/
theorem bostan_odd {m : ℕ} (hm : 0 < m) (p : Fin (m+1) → ℚ[X]) (hp : univ.gcd p = 1)
    (h : ∀ᶠ v : ℕ in atTop, ∑ i, (p i).eval (v:ℚ) * (ordinary (2*m-1) (v+i.val):ℚ) = 0) :
    6 * (rowDegree p:ℤ) ≤ 2*(m:ℤ)^3 - 3*(m:ℤ)^2 + 4*m - 3*(m%2:ℕ) := by
  rw [← degree_ordinary_odd m hm]
  exact mul_le_mul_of_nonneg_left (ordinary_primitive_degree (by omega) (by omega) p hp h)
    (by norm_num)


theorem alternating_even_bound {m : ℕ} (hm : 0 < m) (p : Fin (m+1) → ℚ[X])
    (hp : univ.gcd p = 1)
    (h : ∀ᶠ v : ℕ in atTop, ∑ i, (-1:ℚ)^i.val * (p i).eval (2*(v:ℚ)) *
      (alternating (2*m) (v+i.val):ℚ) = 0) :
    3 * (rowDegree p:ℤ) ≤ (m:ℤ)*(2*(m:ℤ)^2+1) := by
  rw [← degree_alternating_even]
  exact mul_le_mul_of_nonneg_left (alternating_primitive_degree (by omega) (by omega) p hp h)
    (by norm_num)

theorem alternating_odd_bound {m : ℕ} (hm : 0 < m) (p : Fin (m+1) → ℚ[X])
    (hp : univ.gcd p = 1)
    (h : ∀ᶠ v : ℕ in atTop, ∑ i, (-1:ℚ)^i.val * (p i).eval (2*(v:ℚ)) *
      (alternating (2*m+1) (v+i.val):ℚ) = 0) :
    3 * (rowDegree p:ℤ) ≤ 2*(m:ℤ)^3+3*(m:ℤ)^2-2*m+3 := by
  rw [← degree_alternating_odd]
  exact mul_le_mul_of_nonneg_left (alternating_primitive_degree (by omega) (by omega) p hp h)
    (by norm_num)

end BinomialPowerSums.Cofactor
