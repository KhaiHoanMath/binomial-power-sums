import BinomialPowerSums.CofactorRecurrence

/-! # Primitive recurrences of least width

The common polynomial divisor of a coefficient vector has only finitely
many zeros on the sampled rows. Removing it preserves the eventual
recurrence and the two nonzero end coefficients. The divisibilities of
the original cofactor vector need not survive this division.
-/

namespace BinomialPowerSums.Cofactor

open Polynomial Finset Filter

variable {r q m : ℕ}

/-- Divide out the full polynomial gcd, keeping track of the quotient
vector and the common factor in the binomial row variable. -/
theorem Holds.extract_primitive {p : Fin (m+1) → ℚ[X]} (h : Holds r q p)
    (hq : 0 < q) (h0 : p 0 ≠ 0) (hl : p (Fin.last m) ≠ 0) :
    ∃ P : Fin (m+1) → ℚ[X], univ.gcd P = 1 ∧ P 0 ≠ 0 ∧ P (Fin.last m) ≠ 0 ∧
      Holds r q P ∧ ∀ i, p i = univ.gcd p * P i := by
  obtain ⟨P, heq, hP⟩ := Finset.extract_gcd p univ_nonempty
  have hmul (i : Fin (m+1)) : p i = univ.gcd p * P i := heq i (mem_univ i)
  rw [hmul 0] at h0
  rw [hmul (Fin.last m)] at hl
  refine ⟨P, hP, right_ne_zero_of_mul h0, right_ne_zero_of_mul hl,
    (holds_factor P (univ.gcd p) (left_ne_zero_of_mul h0) hq).mp ?_, hmul⟩
  rw [← funext hmul]
  exact h

/-- Each family admits a primitive coefficient vector at the exact
shift width, with the two end coefficients nonzero. -/
theorem primitive_exists (hr : 0 < r) (hq : q = 1 ∨ q = 2)
    (h2 : q = 2 → 2 ≤ r) (hm : m = if q = 1 then (r+1)/2 else r/2) :
    ∃ p : Fin (m+1) → ℚ[X], univ.gcd p = 1 ∧ p 0 ≠ 0 ∧ p (Fin.last m) ≠ 0 ∧
      Holds r q p := by
  obtain ⟨p, hp⟩ := degree_witness hr hq h2 hm
  obtain ⟨P, hP, h0, hl, h, _⟩ :=
    hp.recurrence.extract_primitive (by omega) hp.first hp.last
  exact ⟨P, hP, h0, hl, h⟩

theorem ordinary_primitive_exists (r : ℕ) (hr : 0 < r) :
    ∃ p : Fin ((r+1)/2+1) → ℚ[X], univ.gcd p = 1 ∧ p 0 ≠ 0 ∧
      p (Fin.last ((r+1)/2)) ≠ 0 ∧
      ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℚ) * (ordinary r (n+i.val) : ℚ) = 0 := by
  obtain ⟨p, hp, h0, hl, h⟩ := primitive_exists (m := (r+1)/2) hr (Or.inl rfl) (by omega) rfl
  exact ⟨p, hp, h0, hl, (holds_ordinary p).mp h⟩

theorem alternating_primitive_exists (r : ℕ) (hr : 2 ≤ r) :
    ∃ p : Fin (r/2+1) → ℚ[X], univ.gcd p = 1 ∧ p 0 ≠ 0 ∧
      p (Fin.last (r/2)) ≠ 0 ∧
      ∀ᶠ n : ℕ in atTop, ∑ i, (-1:ℚ)^i.val * (p i).eval (2*(n:ℚ)) *
        (alternating r (n+i.val) : ℚ) = 0 := by
  obtain ⟨p, hp, h0, hl, h⟩ := primitive_exists (r := r) (m := r/2) (by omega)
    (Or.inr rfl) (fun _ ↦ hr) rfl
  exact ⟨p, hp, h0, hl, (holds_alternating p).mp h⟩

end BinomialPowerSums.Cofactor
