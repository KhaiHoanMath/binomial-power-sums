import BinomialPowerSums.BostanBound
import BinomialPowerSums.CofactorExistence
import BinomialPowerSums.NegativeSeparation

/-! # Theorems A.3 and A.4 on the same primitive recurrence

The conclusions hold for every primitive coefficient vector of least
width. The existence results start with only the exponent. The polynomial
variables in the certificate are n (inner) and k (outer).
-/

namespace BinomialPowerSums.RationalCertificate
open Cofactor Negative Polynomial Finset Filter Polynomial.Bivariate
noncomputable section

/-- Both bounds together with the support of the pure row factors. -/
structure PrimitiveBounds (ε : ℚ) (r q m : ℕ) (p : Fin (m+1) → ℚ[X])
    (A : ℚ[X][X]) : Prop where
  primitive : univ.gcd p = 1
  first : p 0 ≠ 0
  last : p (Fin.last m) ≠ 0
  recurrence : Holds r q p
  degree : (rowDegree p:ℤ) ≤ degreeAfterCancellation r q m
  certificate : PolynomialCertificate ε r q p A
  factors : NegativeRowBounds r q p A
  support : ∀ d : ℚ[X], C d ∣ A → d ∣ risingRows r (q*m)

private theorem nonzero_entry {m : ℕ} {p : Fin (m+1) → ℚ[X]} (h : univ.gcd p = 1) :
    ∃ i, p i ≠ 0 := by
  by_contra! he
  have h0 : (0 : ℚ[X]) ∣ univ.gcd p := Finset.dvd_gcd fun i _ ↦ by rw [he i]
  simp [h] at h0

theorem ordinary_primitive_bounds {r : ℕ} (hr : 0 < r)
    (p : Fin ((r+1)/2+1) → ℚ[X]) (hp : univ.gcd p = 1)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℚ) * (ordinary r (n+i.val):ℚ) = 0) :
    ∃ A, PrimitiveBounds 1 r 1 ((r+1)/2) p A ∧
      (swap A).natDegree + (if 6 ∣ r then 1 else 0) = rowDegree p + r*((r+1)/2-1) := by
  obtain ⟨h0,hl⟩ := ordinary_endpoints hr rfl p (nonzero_entry hp) h
  obtain ⟨A,ha,hd⟩ := ordinary_bidegree hr p h0 hl h
  exact ⟨A, ⟨hp,h0,hl,(holds_ordinary _).mpr h,ordinary_primitive_degree hr rfl p hp h,
    ha,ordinary_bounds hr rfl ha,fun _ ↦ ha.equation.primitive_factor_dvd
      (by omega) (by decide) hp⟩,hd⟩

theorem ordinary_certificate_exists (r : ℕ) (hr : 0 < r) :
    ∃ p A, PrimitiveBounds 1 r 1 ((r+1)/2) p A := by
  obtain ⟨p,hp,_,_,h⟩ := ordinary_primitive_exists r hr
  obtain ⟨A,ha,_⟩ := ordinary_primitive_bounds hr p hp h
  exact ⟨p,A,ha⟩

theorem alternating_primitive_bounds {r : ℕ} (hr : 2 ≤ r)
    (p : Fin (r/2+1) → ℚ[X]) (hp : univ.gcd p = 1)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, (-1:ℚ)^i.val * (p i).eval (2*(n:ℚ)) *
      (alternating r (n+i.val):ℚ) = 0) :
    ∃ A, PrimitiveBounds (-1) r 2 (r/2) p A ∧
      (swap A).natDegree = rowDegree p + r*(2*(r/2)-1) := by
  obtain ⟨h0,hl⟩ := alternating_endpoints hr rfl p (nonzero_entry hp) h
  obtain ⟨A,ha,hd⟩ := alternating_bidegree hr p h0 hl h
  exact ⟨A, ⟨hp,h0,hl,(holds_alternating _).mpr h,alternating_primitive_degree hr rfl p hp h,
    ha,alternating_bounds hr rfl ha,fun _ ↦ ha.equation.primitive_factor_dvd
      (by omega) (by decide) hp⟩,hd⟩

theorem alternating_certificate_exists (r : ℕ) (hr : 2 ≤ r) :
    ∃ p A, PrimitiveBounds (-1) r 2 (r/2) p A := by
  obtain ⟨p,hp,_,_,h⟩ := alternating_primitive_exists r hr
  obtain ⟨A,ha,_⟩ := alternating_primitive_bounds hr p hp h
  exact ⟨p,A,ha⟩

end
end BinomialPowerSums.RationalCertificate
