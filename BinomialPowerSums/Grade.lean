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
