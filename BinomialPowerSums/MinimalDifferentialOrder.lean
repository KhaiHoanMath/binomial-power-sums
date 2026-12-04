import BinomialPowerSums.MinimalAperyDegree
import BinomialPowerSums.DifferentialArithmetic
import BinomialPowerSums.DifferentialOrderBound
import BinomialPowerSums.RationalDifferentialOrder

/-! # Lower differential order for every rational representative of a minimal solution -/

namespace BinomialPowerSums.AperySpace

open Filter Polynomial Companions FactorCriterion DifferentialBound ArithmeticTransfer
open scoped Topology

private theorem not_scalar_of_window {w t : ℕ} {u : ℕ → ℚ} (f : ℕ → ℤ)
    (hw : 0 < w+t) (h : PrimeWindow u id w t) :
    ¬∃ c : ℚ, ∀n, u n=c*(f n:ℚ) := by
  rintro ⟨c,hc⟩
  obtain ⟨B,hB⟩ := eventually_atTop.mp (h.and (Tracks.const c).integral)
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes B
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hu,hi⟩ := hB p hp
  have H := (hu hprime).1
  simp only [id_eq,hc,padicNorm.mul] at H
  have hle : ((p:ℚ)^(w+t)) ≤ 1 := H ▸ mul_le_one₀ (hi hprime) (padicNorm.nonneg _) (padicNorm.of_int _)
  exact (not_lt_of_ge hle) (one_lt_pow₀ (by exact_mod_cast hprime.one_lt) hw.ne')

private theorem some_nonzero {u : ℕ → ℚ} (hn : ¬∀ᶠ n in atTop,u n=0) : ∃n,u n≠0 := by
  by_contra! H
  exact hn (Eventually.of_forall H)

/-- Every homogeneous polynomial-coefficient differential equation for the
ordinary representative has order greater than twice its actual Apéry degree.
The representative may differ arbitrarily from its companion expansion on a
finite prefix. -/
theorem ordinary_minimal_differential_order {s d μ : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (ordinary (s+1) n:ℂ)) d)
    (hf : Ann Q (fun n => (ordinary (s+1) n:ℂ)))
    (u : ℕ→ℚ) (hu : Ann Q (fun n => (u n:ℂ))) (hn : ¬∀ᶠ n in atTop,u n=0)
    (P : ℚ[X]) (hP : Tendsto (fun n : ℕ => (u n:ℝ)/(ordinary (s+1) n:ℝ)) atTop
      (𝓝 (aeval (Real.pi^2) P))) (hop : HasOrderAtMost μ (PowerSeries.mk u)) :
    2*P.natDegree<μ := by
  obtain ⟨J,_,⟨c,hc,he⟩,_⟩ := MinimalArithmetic.ordinary_grade_and_growth Q hl hm hf u hu hn
  rw [limitPolynomial_unique Real.transcendental_pi s J c u he P hP,limitPolynomial_degree s J c hc]
  by_cases hj : J=0
  · simpa [hj] using positive_order_of_nonzero u (some_nonzero hn) hop
  have hw := ordinary_prime_window s J (by omega) c hc u he
  apply ordinary_order_bound u (fun n => (ordinary (s+1) n:ℚ)) (by omega) (by simp) _ hw
    (ordinary_shifted_tracks s J c hc u he) hop
  simpa using not_scalar_of_window (fun n => (ordinary (s+1) n:ℤ)) (by omega : 0<2*J+0) hw

/-- The same strict differential-order bound holds for every rational
representative in the minimal alternating solution space. -/
theorem alternating_minimal_differential_order {s d μ : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (alternating (s+2) n:ℂ)) d)
    (hf : Ann Q (fun n => (alternating (s+2) n:ℂ)))
    (u : ℕ→ℚ) (hu : Ann Q (fun n => (u n:ℂ))) (hn : ¬∀ᶠ n in atTop,u n=0)
    (P : ℚ[X]) (hP : Tendsto (fun n : ℕ => (u n:ℝ)/(alternating (s+2) n:ℝ)) atTop
      (𝓝 (aeval (Real.pi^2) P))) (hop : HasOrderAtMost μ (PowerSeries.mk u)) :
    2*P.natDegree<μ := by
  obtain ⟨J,hJ,⟨c,hc,he⟩,_⟩ := MinimalArithmetic.alternating_grade_and_growth (s:=s+1) (by omega)
    Q hl hm hf u hu hn
  have ht : 2*J<s+1 := by omega
  rw [alternatingLimitPolynomial_unique s J (by omega) c u he P hP,alternatingLimitPolynomial_degree s J ht c hc]
  by_cases hj : J=0
  · simpa [hj] using positive_order_of_nonzero u (some_nonzero hn) hop
  obtain ⟨hw,hh⟩ := alternating_prime_windows (s+1) J (by omega) ht c hc u he
  apply alternating_order_bound u (fun n => (alternating (s+2) n:ℚ)) (by omega) (by simp) _ hw hh
    (alternating_shifted_tracks (s+1) J ht c hc u he) hop
  exact not_scalar_of_window (alternating (s+2)) (by omega : 0<1+(2*J-1)) hw

/-- The strict ordinary order bound for an equation over the rational function field. -/
theorem ordinary_minimal_rational_differential_order {s d μ : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (ordinary (s+1) n:ℂ)) d)
    (hf : Ann Q (fun n => (ordinary (s+1) n:ℂ)))
    (u : ℕ→ℚ) (hu : Ann Q (fun n => (u n:ℂ))) (hn : ¬∀ᶠ n in atTop,u n=0)
    (P : ℚ[X]) (hP : Tendsto (fun n : ℕ => (u n:ℝ)/(ordinary (s+1) n:ℝ)) atTop
      (𝓝 (aeval (Real.pi^2) P))) (hop : HasRationalOrderAtMost μ (PowerSeries.mk u)) :
    2*P.natDegree<μ :=
  ordinary_minimal_differential_order Q hl hm hf u hu hn P hP hop.to_polynomial

/-- The strict alternating order bound for an equation over the rational function field. -/
theorem alternating_minimal_rational_differential_order {s d μ : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (alternating (s+2) n:ℂ)) d)
    (hf : Ann Q (fun n => (alternating (s+2) n:ℂ)))
    (u : ℕ→ℚ) (hu : Ann Q (fun n => (u n:ℂ))) (hn : ¬∀ᶠ n in atTop,u n=0)
    (P : ℚ[X]) (hP : Tendsto (fun n : ℕ => (u n:ℝ)/(alternating (s+2) n:ℝ)) atTop
      (𝓝 (aeval (Real.pi^2) P))) (hop : HasRationalOrderAtMost μ (PowerSeries.mk u)) :
    2*P.natDegree<μ :=
  alternating_minimal_differential_order Q hl hm hf u hu hn P hP hop.to_polynomial

end BinomialPowerSums.AperySpace
