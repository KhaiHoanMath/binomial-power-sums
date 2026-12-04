import BinomialPowerSums.OrdinaryGrade
import BinomialPowerSums.AlternatingGrade
import BinomialPowerSums.IntegerLattice

/-! # Bounded denominators among the rational companion combinations -/

namespace BinomialPowerSums

open Finset Companions

/-- The prime divisors appearing in at least one reduced denominator. -/
def denominatorPrimes (u : ℕ → ℚ) : Set ℕ := {p | p.Prime ∧ ∃ n, p ∣ (u n).den}

/-- A fixed integer bounds the denominators of all terms. -/
def HasBoundedDenominators (u : ℕ → ℚ) : Prop := ∃ K : ℕ, ∀ n, (u n).den ≤ K

/-- A fixed constant and an exponential rescaling make every sufficiently late
term integral, as in the manuscript's definition for rational sequence germs. -/
def GloballyBounded (u : ℕ → ℚ) : Prop :=
  ∃ B C N : ℕ, 0 < B ∧ 0 < C ∧ ∀ n ≥ N, ∃ z : ℤ, (B:ℚ)*(C:ℚ)^n*u n = z

theorem globallyBounded_iff_grade_zero (u : ℕ → ℚ) :
    GloballyBounded u ↔ HasDenominatorGrade u 0 := by
  constructor
  · rintro ⟨B, C, N, hB, hC, hu⟩
    apply grade_of_eventually_eq (u := fun n => if N ≤ n then u n else 0)
      (N := N) (fun n hn => if_pos hn)
    refine ⟨1, B*C, by decide, Nat.mul_pos hB hC, fun n => ?_⟩
    by_cases hn : N ≤ n
    · simp only [if_pos hn, pow_zero, one_mul]
      apply (den_dvd_of_clear (u n) (B*C^n) (by simpa using hu n hn)).trans
      rw [mul_pow]
      exact Nat.mul_dvd_mul (dvd_pow_self B (Nat.succ_ne_zero _)) (pow_dvd_pow _ (by omega))
    · simp [hn]
  · rintro ⟨b, C, _, hC, hu⟩
    refine ⟨C, C, 0, hC, hC, fun n _ => ?_⟩
    have hden : (u n).den ∣ C^(n+1) := by simpa using hu n
    have hi := (integral_mul_iff_den_dvd (u n) ((C^(n+1):ℕ):ℤ)).mpr
      (Int.natCast_dvd_natCast.mpr hden)
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hi

/-- For a sequence of finite denominator grade, a finite set of denominator
primes suffices for global boundedness. The fixed factorial supplies all
those primes and their exponents grow at most linearly with the index. -/
theorem grade_zero_of_finite_denominatorPrimes {u : ℕ → ℚ} {s : ℕ}
    (hgrade : HasDenominatorGrade u s) (hfinite : (denominatorPrimes u).Finite) :
    HasDenominatorGrade u 0 := by
  obtain ⟨K, hK⟩ := Set.finite_iff_bddAbove.mp hfinite
  obtain ⟨b, C, _, hC, hu⟩ := hgrade
  let T := K.factorial ^ (s*b) * C
  have hT : 0 < T := Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) hC
  refine ⟨1, T, by decide, hT, fun n => ?_⟩
  rw [pow_zero, one_mul]
  apply (Nat.factorization_prime_le_iff_dvd (Rat.den_nz _) (pow_ne_zero _ hT.ne')).mp
  intro p hp
  by_cases hd : p ∣ (u n).den
  · have hle : p ≤ K := hK ⟨hp, n, hd⟩
    have hf : 1 ≤ K.factorial.factorization p :=
      hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.pos hle)
    have hu' := (Nat.factorization_le_iff_dvd (Rat.den_nz _)
      (mul_ne_zero (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)) (pow_ne_zero _ hC.ne'))).mpr (hu n) p
    simp only [Nat.factorization_mul (pow_ne_zero _ (Nat.lcmUpto_ne_zero _))
      (pow_ne_zero _ hC.ne'), Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, nsmul_eq_mul, Nat.factorization_lcmUpto _ hp] at hu'
    apply hu'.trans
    simp only [T, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
      Nat.factorization_mul (pow_ne_zero _ (Nat.factorial_ne_zero _)) hC.ne', Finsupp.add_apply]
    have h₁ := Nat.mul_le_mul_left s (Nat.log_le_self p (b*n))
    have h₂ := Nat.mul_le_mul_left ((n+1)*(s*b)) hf
    nlinarith
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

/-- A uniform bound on denominators bounds every prime in their support. -/
theorem finite_denominatorPrimes_of_bounded {u : ℕ → ℚ} (h : HasBoundedDenominators u) :
    (denominatorPrimes u).Finite := by
  obtain ⟨K, hK⟩ := h
  apply Set.finite_iff_bddAbove.mpr
  refine ⟨K, ?_⟩
  rintro p ⟨_, n, hp⟩
  exact (Nat.le_of_dvd (Rat.den_pos _) hp).trans (hK n)

/-- A bound on a tail extends across the finite initial segment. -/
theorem bounded_denominators_of_tail {u : ℕ → ℚ} {N B : ℕ}
    (h : ∀ n ≥ N, (u n).den ≤ B) : HasBoundedDenominators u := by
  refine ⟨max B ((range N).sup (fun n ↦ (u n).den)), fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (h n hn).trans (le_max_left _ _)
  · exact (Finset.le_sup (f := fun n => (u n).den) (mem_range.mpr (by omega))).trans (le_max_right _ _)

/-- Bounded denominators, finite prime support and global boundedness agree
on an exact-grade family whose degree-zero sequences have bounded denominators. -/
private theorem bounded_classification {u : ℕ → ℚ} {J : ℕ}
    (hg : IsLeast {s | HasDenominatorGrade u s} (2*J))
    (hb : J = 0 → HasBoundedDenominators u) :
    (HasBoundedDenominators u ↔ J = 0) ∧ ((denominatorPrimes u).Finite ↔ J = 0) ∧
      (GloballyBounded u ↔ J = 0) := by
  have h₀ : HasDenominatorGrade u 0 → J = 0 := fun h => by
    have := hg.2 h
    omega
  have hf : (denominatorPrimes u).Finite → J = 0 :=
    fun h => h₀ (grade_zero_of_finite_denominatorPrimes hg.1 h)
  exact ⟨⟨fun h => hf (finite_denominatorPrimes_of_bounded h), hb⟩,
    ⟨hf, fun h => finite_denominatorPrimes_of_bounded (hb h)⟩,
    (globallyBounded_iff_grade_zero u).trans ⟨h₀, fun h => by simpa [h] using hg.1⟩⟩

/-- Only the ordinary scalar direction has bounded denominators, a finite
set of denominator primes, or global boundedness. Finite changes are allowed. -/
theorem ordinary_bounded_denominators_iff (r J : ℕ) (hr : 0 < r) (c : ℕ → ℚ) (hc : c J ≠ 0)
    (u : ℕ → ℚ) {N : ℕ}
    (hu : ∀ n ≥ N, u n = ∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) :
    (HasBoundedDenominators u ↔ J = 0) ∧ ((denominatorPrimes u).Finite ↔ J = 0) ∧
      (GloballyBounded u ↔ J = 0) := by
  apply bounded_classification (ordinary_companion_germ_exact_grade r J hr c hc u hu)
  rintro rfl
  apply bounded_denominators_of_tail (N := N) (B := (c 0).den)
  intro n hn
  rw [hu n hn]
  simp only [zero_add, sum_range_one, ordinaryCompanion_zero]
  apply Nat.le_of_dvd (c 0).den_pos
  simpa using Rat.mul_den_dvd (c 0) ((ordinary r n : ℕ) : ℚ)

/-- The corresponding classification for the alternating recurrence range. -/
theorem alternating_bounded_denominators_iff (r J : ℕ) (hr : 2*J+1 < r) (c : ℕ → ℚ) (hc : c J ≠ 0)
    (u : ℕ → ℚ) {N : ℕ}
    (hu : ∀ n ≥ N, u n = ∑ j ∈ range (J+1), c j * alternatingCompanion r j n) :
    (HasBoundedDenominators u ↔ J = 0) ∧ ((denominatorPrimes u).Finite ↔ J = 0) ∧
      (GloballyBounded u ↔ J = 0) := by
  apply bounded_classification (alternating_companion_germ_exact_grade r J hr c hc u hu)
  rintro rfl
  apply bounded_denominators_of_tail (N := N) (B := (c 0).den)
  intro n hn
  rw [hu n hn]
  simp only [zero_add, sum_range_one, alternatingCompanion_zero]
  apply Nat.le_of_dvd (c 0).den_pos
  simpa using Rat.mul_den_dvd (c 0) ((alternating r n : ℤ) : ℚ)

/-- Integer-valued rational germs allow any finite initial segment. -/
def EventuallyIntegral (u : ℕ → ℚ) : Prop := ∃ A, ∀ n ≥ A, ∃ z : ℤ, u n = z

/-- An eventually integral sequence has bounded denominators. -/
theorem bounded_of_eventuallyIntegral {u : ℕ → ℚ} (hi : EventuallyIntegral u) :
    HasBoundedDenominators u := by
  obtain ⟨A, ha⟩ := hi
  apply bounded_denominators_of_tail (N := A) (B := 1)
  intro n hn
  obtain ⟨z, hz⟩ := ha n hn
  simp [hz]

/-- The ordinary lattice of integer-valued companion germs is generated by
half the original binomial sum. -/
theorem ordinary_eventuallyIntegral_iff (r J : ℕ) (hr : 2 ≤ r) (c : ℕ → ℚ) (hc : c J ≠ 0)
    (u : ℕ → ℚ) {N : ℕ}
    (hu : ∀ n ≥ N, u n = ∑ j ∈ range (J+1), c j * ordinaryCompanion r j n) :
    EventuallyIntegral u ↔ J = 0 ∧ (c 0).den ∣ 2 := by
  constructor
  · intro hi
    obtain rfl := (ordinary_bounded_denominators_iff r J (by omega) c hc u hu).1.mp
      (bounded_of_eventuallyIntegral hi)
    obtain ⟨A, ha⟩ := hi
    refine ⟨rfl, (ordinary_integral_multiples (N := A+N+1) hr (by omega) (c 0)).mp ?_⟩
    intro n hn
    simpa [hu n (by omega)] using ha n (by omega)
  · rintro ⟨rfl, h⟩
    refine ⟨N+1, fun n hn => ?_⟩
    simpa [hu n (by omega)] using
      (ordinary_integral_multiples (N := N+1) hr (by omega) (c 0)).mpr h n hn

/-- The corresponding alternating lattice has the squarefree denominator
classified in the tail gcd theorem. -/
theorem alternating_eventuallyIntegral_iff (r J : ℕ) (hr : 2*J+1 < r) (c : ℕ → ℚ) (hc : c J ≠ 0)
    (u : ℕ → ℚ) {N : ℕ}
    (hu : ∀ n ≥ N, u n = ∑ j ∈ range (J+1), c j * alternatingCompanion r j n) :
    EventuallyIntegral u ↔ J = 0 ∧ (c 0).den ∣ latticeDenominator r := by
  constructor
  · intro hi
    obtain rfl := (alternating_bounded_denominators_iff r J hr c hc u hu).1.mp
      (bounded_of_eventuallyIntegral hi)
    obtain ⟨A, ha⟩ := hi
    refine ⟨rfl, (alternating_integral_multiples (N := A+N+1) (by omega) (by omega) (c 0)).mp ?_⟩
    intro n hn
    simpa [hu n (by omega)] using ha n (by omega)
  · rintro ⟨rfl, h⟩
    refine ⟨N+1, fun n hn => ?_⟩
    simpa [hu n (by omega)] using
      (alternating_integral_multiples (N := N+1) (by omega) (by omega) (c 0)).mpr h n hn

end BinomialPowerSums
