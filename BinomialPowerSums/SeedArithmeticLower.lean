import BinomialPowerSums.SeedJetEquation
import BinomialPowerSums.DifferentialArithmetic
import BinomialPowerSums.DifferentialOrderBound

/-! # Arithmetic lower bounds for every seed differential order

The prime-window obstruction bounds the order of every positive-index
companion strictly below by twice its index. Rational-output transfer then
gives a lower bound for the seed itself. Choosing the largest admissible
index yields `2 * (width - 1)` for both families and every exponent at least
three. These bounds concern linear differential equations, independently
of the unresolved higher algebraic-independence statements.
-/

namespace BinomialPowerSums.SeedArithmeticLower

open PowerSeries Filter Finset DifferentialEquation DifferentialBound FactorCriterion OreProduct
open AperySpace Companions CompanionJets ArithmeticTransfer
open scoped LaurentSeries RatFunc

noncomputable section

private theorem non_scalar_of_window {u : ℕ → ℚ} {w t : ℕ} (f : ℕ → ℤ)
    (hw : 0 < w + t) (h : PrimeWindow u id w t) :
    ¬ ∃ a : ℚ, ∀ n, u n = a * (f n : ℚ) := by
  rintro ⟨a, ha⟩
  obtain ⟨B, hB⟩ := eventually_atTop.mp (h.and (Tracks.const a).integral)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes B
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hu, hi⟩ := hB p hp
  have H := (hu hprime).1
  simp only [id_eq, ha, padicNorm.mul] at H
  have hle : (p : ℚ) ^ (w + t) ≤ 1 := H ▸
    mul_le_one₀ (hi hprime) (padicNorm.nonneg _) (padicNorm.of_int _)
  exact (not_lt_of_ge hle)
    (one_lt_pow₀ (by exact_mod_cast hprime.one_lt) hw.ne')

/-- A positive-index ordinary companion has order greater than twice its
index. Admissibility for a minimal recurrence is not needed for this bound. -/
theorem ordinary_companion_order {s J k : ℕ} (hJ : 0 < J)
    (hk : HasRationalOrderAtMost k (mk (ordinaryCompanion (s + 1) J))) : 2 * J < k := by
  let c : ℕ → ℚ := fun j ↦ if j = J then 1 else 0
  have hc : c J ≠ 0 := by simp [c]
  have he : ∀ᶠ n in atTop, ordinaryCompanion (s + 1) J n =
      ∑ j ∈ range (J + 1), c j * ordinaryCompanion (s + 1) j n := by
    filter_upwards with n
    simp [c]
  have hw := ordinary_prime_window s J hJ c hc _ he
  exact ordinary_order_bound _ (fun n ↦ (ordinary (s + 1) n : ℚ))
    (by omega) (by simp)
    (by simpa using non_scalar_of_window (fun n ↦ (ordinary (s + 1) n : ℤ)) (by omega) hw) hw
    (ordinary_shifted_tracks s J c hc _ he) hk.to_polynomial

/-- The two prime windows give the same strict order bound for every
positive admissible alternating companion. -/
theorem alternating_companion_order {s J k : ℕ} (hJ : 0 < J) (hs : 2 * J < s)
    (hk : HasRationalOrderAtMost k (mk (alternatingCompanion (s + 1) J))) : 2 * J < k := by
  let c : ℕ → ℚ := fun j ↦ if j = J then 1 else 0
  have hc : c J ≠ 0 := by simp [c]
  have he : ∀ᶠ n in atTop, alternatingCompanion (s + 1) J n =
      ∑ j ∈ range (J + 1), c j * alternatingCompanion (s + 1) j n := by
    filter_upwards with n
    simp [c]
  obtain ⟨hw, hh⟩ := alternating_prime_windows s J hJ hs c hc _ he
  exact alternating_order_bound _ (fun n ↦ (alternating (s + 1) n : ℚ))
    (by omega) (by simp) (non_scalar_of_window (alternating (s + 1)) (by omega) hw) hw hh
    (alternating_shifted_tracks s J hs c hc _ he) hk.to_polynomial

/-- Uniform strict companion bound for both labels. -/
theorem companion_order (f : Label) (j : Fin f.width) (hj : 0 < j.val) {k : ℕ}
    (hk : HasRationalOrderAtMost k (mk (f.companion j))) : 2 * j.val < k := by
  cases f with
  | ordinary s => exact ordinary_companion_order (s := s + 2) hj hk
  | alternating s =>
    exact alternating_companion_order (s := s + 2) hj
      (by have := j.isLt; simp only [Label.width] at *; omega) hk

private theorem companion_formula (f : Label) (j : Fin f.width) :
    ∃ μ L z, InhomogeneousFormula (mk (f.companion f.seedIndex))
      (mk (f.companion j)) μ L z := by
  have hm : HasLeastRecurrenceOrder f.source f.width := by
    cases f with
    | ordinary s => exact ordinary_least_order (s + 3) (by omega)
    | alternating s => exact alternating_least_order (r := s + 3) (by omega)
  obtain ⟨P, _, hd, N, h⟩ := hm.1
  let Q := ofPolynomial f.width P
  have hl : Q (Fin.last f.width) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hd
  have hf : Ann Q f.source :=
    (ann_ofPolynomial_iff _ P _).mpr (eventually_atTop.mpr ⟨N, h⟩)
  have ha : Ann Q (fun n ↦ (f.companion j n : ℂ)) :=
    (mem_rationalSolutions Q (f.companion j)).mp
      (by rw [f.solution_space Q hl hf]; exact f.companion_mem j)
  have hn := companion_not_eventually_zero f j
  cases f with
  | ordinary s =>
    have he : ordinaryCompanion (s + 3) 0 = fun n ↦ (ordinary (s + 3) n : ℚ) :=
      funext (ordinaryCompanion_zero (s + 3))
    simpa only [Label.companion, Label.seedIndex, he]
      using ordinary_inhomogeneous_formula (r := s + 3) (by omega) Q hl hm hf
        (ordinaryCompanion (s + 3) j.val) ha hn
  | alternating s =>
    have he : alternatingCompanion (s + 3) 0 = fun n ↦ (alternating (s + 3) n : ℚ) :=
      funext (alternatingCompanion_zero (s + 3))
    simpa only [Label.companion, Label.seedIndex, he]
      using alternating_inhomogeneous_formula (r := s + 3) (by omega) Q hl hm hf
        (alternatingCompanion (s + 3) j.val) ha hn

/-- Every admissible index yields an unconditional lower bound on the
order of a rational differential equation for its seed. -/
theorem seed_order_at_index (f : Label) (j : Fin f.width) {k : ℕ}
    (hk : HasRationalOrderAtMost k (mk (f.companion f.seedIndex))) : 2 * j.val ≤ k := by
  by_cases hj : j.val = 0
  · simp [hj]
  obtain ⟨μ, L, z, h⟩ := companion_formula f j
  have hμ : μ ≤ k := h.seedOrder.2 hk
  by_cases hz : z = 0
  · have hbound := companion_order f j (Nat.pos_of_ne_zero hj) (h.homogeneous hz).1.1
    omega
  · have hbound := companion_order f j (Nat.pos_of_ne_zero hj) (h.inhomogeneous hz).1.1
    omega

/-- The largest admissible companion gives a bound for every exponent
in both families: twice the recurrence width minus two. -/
theorem seed_order (f : Label) {k : ℕ}
    (hk : HasRationalOrderAtMost k (mk (f.companion f.seedIndex))) :
    2 * (f.width - 1) ≤ k := by
  have hw : 0 < f.width := by cases f <;> simp [Label.width]
  exact seed_order_at_index f ⟨f.width - 1, by omega⟩ hk

/-- Extension of constants preserves the same lower bound. -/
theorem seed_complex_order (f : Label) {k : ℕ}
    (hk : HasComplexOrderAtMost k (mk (f.companion f.seedIndex))) :
    2 * (f.width - 1) ≤ k :=
  seed_order f ((hasComplexOrderAtMost_iff _ _).mp hk)

end
end BinomialPowerSums.SeedArithmeticLower
