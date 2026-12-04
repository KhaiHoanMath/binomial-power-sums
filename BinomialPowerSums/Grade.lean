import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! # Denominator filtration of rational coefficients

For rational coefficients, integrality after multiplication by a positive
integer is equivalent to divisibility by the reduced denominator. The grade
condition below is the denominator part of the Fischler–Rivoal filtration.
The analytic and differential conditions on a G-function are separate.
-/

namespace BinomialPowerSums

/-- The denominator condition defining level `s` for a sequence over ℚ. -/
def HasDenominatorGrade (u : ℕ → ℚ) (s : ℕ) : Prop :=
  ∃ b C : ℕ, 0 < b ∧ 0 < C ∧
    ∀ n, (u n).den ∣ Nat.lcmUpto (b*n) ^ s * C ^ (n+1)

/-- Strong denominator growth at prime indices rules out all smaller grades,
even after dilation of the lcm range and exponential rescaling. -/
theorem grade_lower_bound_of_prime_denominators {u : ℕ → ℚ} {q s : ℕ}
    (hpDen : ∃ N, ∀ p ≥ N, p.Prime → p ^ q ∣ (u p).den)
    (hgrade : HasDenominatorGrade u s) : q ≤ s := by
  obtain ⟨N, hden⟩ := hpDen
  obtain ⟨b, C, hb, hC, h⟩ := hgrade
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (N+b+C+1)
  have hbp : b < p := by omega
  have hCp : C < p := by omega
  have hlog : p.log (b*p) = 1 := Nat.log_eq_one_iff'.2
    ⟨by simpa using (Nat.mul_le_mul_right p hb : 1*p ≤ b*p),
     Nat.mul_lt_mul_of_pos_right hbp hprime.pos⟩
  have hnC : ¬ p ∣ C := fun h ↦ hCp.not_ge (Nat.le_of_dvd hC h)
  have hl := Nat.lcmUpto_ne_zero (b*p)
  have hz := (hprime.pow_dvd_iff_le_factorization
    (mul_ne_zero (pow_ne_zero s hl) (pow_ne_zero (p+1) hC.ne'))).mp
    ((hden p (by omega) hprime).trans (h p))
  simpa [Nat.factorization_mul (pow_ne_zero s hl) (pow_ne_zero (p+1) hC.ne'),
    Nat.factorization_pow, Nat.factorization_lcmUpto _ hprime, hlog,
    Nat.factorization_eq_zero_of_not_dvd hnC] using hz

/-- Increasing the exponent only enlarges a level of the denominator filtration. -/
theorem HasDenominatorGrade.mono {u : ℕ → ℚ} {s t : ℕ}
    (hu : HasDenominatorGrade u s) (hst : s ≤ t) : HasDenominatorGrade u t := by
  obtain ⟨b, C, hb, hC, h⟩ := hu
  exact ⟨b, C, hb, hC, fun n ↦ (h n).trans (Nat.mul_dvd_mul (pow_dvd_pow _ hst) (dvd_refl _))⟩

theorem lcmUpto_dvd_of_le {a b : ℕ} (hab : a ≤ b) : Nat.lcmUpto a ∣ Nat.lcmUpto b := by
  exact Finset.lcm_mono (Finset.Icc_subset_Icc_right hab)

/-- The sequences at each grade form a rational vector space. -/
theorem HasDenominatorGrade.sub {u v : ℕ → ℚ} {s : ℕ}
    (hu : HasDenominatorGrade u s) (hv : HasDenominatorGrade v s) :
    HasDenominatorGrade (fun n ↦ u n - v n) s := by
  obtain ⟨a, A, ha, hA, h₁⟩ := hu
  obtain ⟨b, B, hb, hB, h₂⟩ := hv
  refine ⟨a+b, A*B, by omega, Nat.mul_pos hA hB, fun n ↦ (Rat.sub_den_dvd_lcm _ _).trans ?_⟩
  apply Nat.lcm_dvd
  · apply (h₁ n).trans
    exact Nat.mul_dvd_mul
      (pow_dvd_pow_of_dvd (lcmUpto_dvd_of_le (Nat.mul_le_mul_right n (by omega))) s)
      (pow_dvd_pow_of_dvd (dvd_mul_right A B) _)
  · apply (h₂ n).trans
    exact Nat.mul_dvd_mul
      (pow_dvd_pow_of_dvd (lcmUpto_dvd_of_le (Nat.mul_le_mul_right n (by omega))) s)
      (pow_dvd_pow_of_dvd (dvd_mul_left B A) _)

theorem HasDenominatorGrade.smul {u : ℕ → ℚ} {s : ℕ} (hu : HasDenominatorGrade u s)
    (c : ℚ) : HasDenominatorGrade (fun n ↦ c * u n) s := by
  obtain ⟨b, C, hb, hC, h⟩ := hu
  refine ⟨b, c.den * C, hb, Nat.mul_pos c.den_pos hC, fun n ↦ ?_⟩
  apply (Rat.mul_den_dvd _ _).trans
  rw [mul_pow]
  have hf := Nat.mul_dvd_mul (dvd_pow_self c.den (Nat.succ_ne_zero n)) (h n)
  simpa only [Nat.succ_eq_add_one, mul_left_comm, mul_assoc, mul_comm] using hf

/-- Removing all terms of smaller grade recovers the top term. -/
theorem top_grade_le_of_combination {u v : ℕ → ℚ} {s : ℕ} {c : ℚ} (hc : c ≠ 0)
    (hs : HasDenominatorGrade (fun n ↦ v n + c*u n) s) (hv : HasDenominatorGrade v s) :
    HasDenominatorGrade u s := by
  have h := (hs.sub hv).smul c⁻¹
  simpa [← mul_assoc, hc] using h

/-- A prime-index lower bound together with an upper denominator estimate
computes the least grade. -/
theorem exact_grade_of_prime_denominators {u : ℕ → ℚ} {q : ℕ}
    (hupper : HasDenominatorGrade u q)
    (hpDen : ∃ N, ∀ p ≥ N, p.Prime → p ^ q ∣ (u p).den) :
    IsLeast {s | HasDenominatorGrade u s} q :=
  ⟨hupper, fun _ hs ↦ grade_lower_bound_of_prime_denominators hpDen hs⟩

/-- Finite changes to a representative preserve denominator grade. -/
theorem grade_of_eventually_eq {u v : ℕ → ℚ} {s N : ℕ}
    (huv : ∀ n ≥ N, u n = v n) (hu : HasDenominatorGrade u s) :
    HasDenominatorGrade v s := by
  classical
  obtain ⟨b, C, hb, hC, h⟩ := hu
  let D := (Finset.range N).prod (fun n => (v n).den)
  have hD : 0 < D := Finset.prod_pos fun n _ ↦ (v n).den_pos
  refine ⟨b, C*D, hb, Nat.mul_pos hC hD, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · rw [← huv n hn]
    exact (h n).trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (dvd_mul_right C D) _))
  · have hv : (v n).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
    exact hv.trans ((dvd_mul_left D C).trans
      ((dvd_pow_self (C*D) (Nat.succ_ne_zero n)).trans (dvd_mul_left _ _)))

end BinomialPowerSums
