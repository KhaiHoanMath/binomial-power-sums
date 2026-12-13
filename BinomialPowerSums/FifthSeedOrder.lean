import BinomialPowerSums.SeedJetEquation
import BinomialPowerSums.DifferentialArithmetic
import BinomialPowerSums.DifferentialOrderBound

/-! # Exact differential order of the ordinary fifth-power seed

The second companion has its first denominator jump of size four. The
prime-window argument therefore excludes every homogeneous equation of
order at most four for that companion. Its rational-output transfer from
the seed increases the least order by at most one, whereas the tensor-chain
bound gives order at most four for the seed. These two bounds coincide.

These are exact *linear differential orders*. No claim about algebraic
independence of four seed derivatives is needed or asserted here.
-/

namespace BinomialPowerSums.FifthSeedOrder

open PowerSeries Filter Finset DifferentialEquation DifferentialBound FactorCriterion OreProduct
open AperySpace Companions CompanionJets ArithmeticTransfer
open scoped LaurentSeries RatFunc

noncomputable section

private theorem non_scalar_of_window {u : ℕ → ℚ}
    (h : PrimeWindow u id 4 0) :
    ¬ ∃ a : ℚ, ∀ n, u n = a * (ordinary 5 n : ℚ) := by
  rintro ⟨a, ha⟩
  obtain ⟨B, hB⟩ := eventually_atTop.mp (h.and (Tracks.const a).integral)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes B
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hu, hi⟩ := hB p hp
  have H := (hu hprime).1
  simp only [id_eq, ha, padicNorm.mul, add_zero] at H
  have hle : (p : ℚ) ^ 4 ≤ 1 := H ▸
    mul_le_one₀ (hi hprime) (padicNorm.nonneg _) (padicNorm.of_int _)
  exact (not_lt_of_ge hle)
    (one_lt_pow₀ (by exact_mod_cast hprime.one_lt) (by decide : (4 : ℕ) ≠ 0))

/-- The top admissible companion at exponent five has homogeneous
differential order strictly greater than four. -/
theorem top_companion_order_lower {k : ℕ}
    (hk : HasRationalOrderAtMost k (mk (ordinaryCompanion 5 2))) : 4 < k := by
  let c : ℕ → ℚ := fun j ↦ if j = 2 then 1 else 0
  have hc : c 2 ≠ 0 := by simp [c]
  have he : ∀ᶠ n in atTop, ordinaryCompanion 5 2 n =
      ∑ j ∈ range (2 + 1), c j * ordinaryCompanion 5 j n := by
    filter_upwards with n
    simp [c]
  have hw : PrimeWindow (ordinaryCompanion 5 2) id 4 0 :=
    ordinary_prime_window 4 2 (by decide) c hc _ he
  exact ordinary_order_bound _ (fun n ↦ (ordinary 5 n : ℚ))
    (by decide : 0 < 4) (by simp) (non_scalar_of_window hw) hw
    (ordinary_shifted_tracks 4 2 c hc _ he) hk.to_polynomial

private theorem top_companion_formula :
    ∃ μ L z, InhomogeneousFormula (mk fun n ↦ (ordinary 5 n : ℚ))
      (mk (ordinaryCompanion 5 2)) μ L z := by
  let f := Label.ordinary 2
  let j : Fin f.width := ⟨2, by decide⟩
  have hm : HasLeastRecurrenceOrder f.source f.width :=
    ordinary_least_order 5 (by decide)
  obtain ⟨P, _, hd, N, h⟩ := hm.1
  let Q := ofPolynomial f.width P
  have hl : Q (Fin.last f.width) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hd
  have hf : Ann Q f.source :=
    (ann_ofPolynomial_iff _ P _).mpr (eventually_atTop.mpr ⟨N, h⟩)
  have ha : Ann Q (fun n ↦ (f.companion j n : ℂ)) :=
    (mem_rationalSolutions Q (f.companion j)).mp
      (by rw [f.solution_space Q hl hf]; exact f.companion_mem j)
  exact ordinary_inhomogeneous_formula (r := 5) (by decide) Q hl hm hf
    (f.companion j) ha (companion_not_eventually_zero f j)

/-- The ordinary fifth-power seed has exact rational differential order
four, and its second companion has exact rational differential order five. -/
theorem seed_and_top_companion_orders :
    IsLeast {k | HasRationalOrderAtMost k (mk fun n ↦ (ordinary 5 n : ℚ))} 4 ∧
      IsLeast {k | HasRationalOrderAtMost k (mk (ordinaryCompanion 5 2))} 5 := by
  obtain ⟨μ, L, z, h⟩ := top_companion_formula
  have hupper : μ ≤ 4 := h.seedOrder.2
    (TensorChains.ordinary_order_upper 5 (by decide))
  have hz : z ≠ 0 := by
    intro hz
    have hlower := top_companion_order_lower (h.homogeneous hz).1.1
    omega
  have hcomp := (h.inhomogeneous hz).1
  have hlower := top_companion_order_lower hcomp.1
  have hμ : μ = 4 := by omega
  exact ⟨hμ ▸ h.seedOrder, by simpa [hμ] using hcomp⟩

/-- Exact ordinary fifth-power differential order over `ℚ(z)`. -/
theorem least_rational :
    IsLeast {k | HasRationalOrderAtMost k (mk fun n ↦ (ordinary 5 n : ℚ))} 4 :=
  seed_and_top_companion_orders.1

/-- Extending the constants preserves the exact fifth-power seed order. -/
theorem least_complex :
    IsLeast {k | HasComplexOrderAtMost k (mk fun n ↦ (ordinary 5 n : ℚ))} 4 :=
  (least_complex_order_iff _ _).mpr least_rational

/-- Exact order of the second ordinary fifth-power companion over `ℚ(z)`. -/
theorem top_companion_least_rational :
    IsLeast {k | HasRationalOrderAtMost k (mk (ordinaryCompanion 5 2))} 5 :=
  seed_and_top_companion_orders.2

/-- Exact order of the second ordinary fifth-power companion over `ℂ(z)`. -/
theorem top_companion_least_complex :
    IsLeast {k | HasComplexOrderAtMost k (mk (ordinaryCompanion 5 2))} 5 :=
  (least_complex_order_iff _ _).mpr top_companion_least_rational

end
end BinomialPowerSums.FifthSeedOrder
