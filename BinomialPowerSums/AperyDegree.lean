import BinomialPowerSums.OrdinaryLimitSpace
import BinomialPowerSums.GermRates
import BinomialPowerSums.GFunctions

/-! # The degree of the ordinary Apéry limit and denominator growth -/

namespace BinomialPowerSums.AperySpace

open Finset Filter Polynomial Companions AperyConstants
open scoped Topology

/-- The rational polynomial in π² representing the ordinary Apéry limit. -/
noncomputable def limitPolynomial (s J : ℕ) (c : ℕ → ℚ) : Polynomial ℚ :=
  ∑ j ∈ range (J+1), monomial j (c j*phi (s+1) j)

theorem limitPolynomial_degree (s J : ℕ) (c : ℕ → ℚ) (hc : c J ≠ 0) :
    (limitPolynomial s J c).natDegree = J := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le ..).trans (mem_range_succ_iff.mp hi)
  · simp [limitPolynomial,finsetSum_coeff,coeff_monomial, hc, (phi_pos s J).ne']

theorem limitPolynomial_tendsto (s J : ℕ) (c : ℕ → ℚ) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * ordinaryCompanion (s+1) j n) :
    Tendsto (fun n : ℕ => (u n:ℝ)/(ordinary (s+1) n:ℝ)) atTop
      (𝓝 (aeval (Real.pi^2) (limitPolynomial s J c))) := by
  have hfin : ∀ᶠ n in atTop, u n = ∑ j : Fin (J+1), c j.val * ordinaryCompanion (s+1) j.val n := by
    filter_upwards [hu] with n hn
    rwa [Fin.sum_univ_eq_sum_range (fun j => c j * ordinaryCompanion (s+1) j n)]
  have h := ordinary_combination_apery_limit s (J+1) (fun j => c j.val) u hfin
  convert h using 2
  rw [limitPolynomial,map_sum,Fin.sum_univ_eq_sum_range (fun j =>
    (c j:ℝ)*((phi (s+1) j:ℝ)*Real.pi^(2*j)))]
  apply sum_congr rfl
  intro i _
  rw [aeval_monomial,map_mul,pow_mul]
  change (c i:ℝ) * (phi (s+1) i:ℝ) * _ = _
  ring

/-- Uniqueness of the polynomial in π², relying only on transcendence of π
and uniqueness of real limits. -/
theorem limitPolynomial_unique (hpi : Transcendental ℤ Real.pi) (s J : ℕ) (c : ℕ → ℚ)
    (u : ℕ → ℚ) (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * ordinaryCompanion (s+1) j n)
    (P : Polynomial ℚ)
    (hp : Tendsto (fun n : ℕ => (u n:ℝ)/(ordinary (s+1) n:ℝ)) atTop (𝓝 (aeval (Real.pi^2) P))) :
    P = limitPolynomial s J c := by
  have hq : Transcendental ℚ Real.pi := fun h => hpi ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h)
  have h2 : Transcendental ℚ (Real.pi^2) := by
    have h := hq.aeval (X^2) (by simp) (by simp)
    have he : aeval Real.pi (X^2 : Polynomial ℚ) = Real.pi^2 := by
      rw [map_pow, aeval_X]
    exact he ▸ h
  exact (transcendental_iff_injective.mp h2) (tendsto_nhds_unique hp (limitPolynomial_tendsto s J c u hu))

/-- For any representative of an admissible nonzero rational combination,
the rate of common-denominator growth and its exact G-function grade are
both twice the degree of the polynomial describing its Apéry limit. -/
theorem ordinary_growth_grade_of_limit (hpi : Transcendental ℤ Real.pi) (s J A : ℕ)
    (hJ : 2*J < s+1) (c : ℕ → ℚ) (hc : c J ≠ 0) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * ordinaryCompanion (s+1) j n)
    (P : Polynomial ℚ)
    (hp : Tendsto (fun n : ℕ => (u n:ℝ)/(ordinary (s+1) n:ℝ)) atTop (𝓝 (aeval (Real.pi^2) P))) :
    IsRationalGFunction u ∧ IsLeast {d | HasDenominatorGrade u d} (2*P.natDegree) ∧
      Tendsto (fun n : ℕ => Real.log (commonDenominator u A n)/n) atTop (𝓝 (2*P.natDegree:ℝ)) := by
  rw [limitPolynomial_unique hpi s J c u hu P hp,limitPolynomial_degree s J c hc]
  obtain ⟨h₁,h₂⟩ := ordinary_gFunction_exact_grade (s+1) J hJ c hc u hu
  exact ⟨h₁,h₂,ordinary_germ_denominator_growth (s+1) J A (by omega) c hc u hu⟩

end BinomialPowerSums.AperySpace
