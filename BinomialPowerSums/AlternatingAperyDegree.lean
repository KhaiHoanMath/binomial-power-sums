import BinomialPowerSums.AlternatingPeriodSpace

/-! # Arithmetic degree of the alternating Apéry polynomial -/

namespace BinomialPowerSums.AperySpace

open Filter Finset Companions AperyConstants Polynomial
open scoped Topology

/-- The rational polynomial in π² representing the alternating Apéry limit. -/
noncomputable def alternatingLimitPolynomial (s J : ℕ) (c : ℕ → ℚ) : Polynomial ℚ :=
  ∑ j ∈ range (J+1), monomial j (c j*beta (s+2) j)

theorem alternatingLimitPolynomial_degree (s J : ℕ) (hJ : 2*J < s+1) (c : ℕ → ℚ) (hc : c J ≠ 0) :
    (alternatingLimitPolynomial s J c).natDegree = J := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le ..).trans (mem_range_succ_iff.mp hi)
  · simp [alternatingLimitPolynomial,finsetSum_coeff,coeff_monomial, hc, (beta_pos s J hJ).ne']

theorem alternatingLimitPolynomial_tendsto (s J : ℕ) (hJ : 2*J < s+2) (c : ℕ → ℚ) (u : ℕ → ℚ)
    (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * alternatingCompanion (s+2) j n) :
    Tendsto (fun n : ℕ => (u n:ℝ)/(alternating (s+2) n:ℝ)) atTop
      (𝓝 (aeval (Real.pi^2) (alternatingLimitPolynomial s J c))) := by
  have hfin : ∀ᶠ n in atTop, u n = ∑ j : Fin (J+1), c j.val * alternatingCompanion (s+2) j.val n := by
    filter_upwards [hu] with n hn
    rwa [Fin.sum_univ_eq_sum_range (fun j => c j * alternatingCompanion (s+2) j n)]
  have h := alternating_combination_apery_limit (s+2) (J+1) (by omega) (fun j => by have := j.isLt; omega) (fun j => c j.val) u hfin
  convert h using 2
  rw [alternatingLimitPolynomial,map_sum,Fin.sum_univ_eq_sum_range (fun j =>
    (c j:ℝ)*((beta (s+2) j:ℝ)*Real.pi^(2*j)))]
  apply sum_congr rfl
  intro i _
  rw [aeval_monomial,map_mul,pow_mul]
  change (c i:ℝ) * (beta (s+2) i:ℝ) * _ = _
  ring

/-- Uniqueness of the polynomial in π², relying only on transcendence of π
and uniqueness of real limits. -/
theorem alternatingLimitPolynomial_unique (s J : ℕ) (hJ : 2*J < s+2) (c : ℕ → ℚ)
    (u : ℕ → ℚ) (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * alternatingCompanion (s+2) j n)
    (P : Polynomial ℚ)
    (hp : Tendsto (fun n : ℕ => (u n:ℝ)/(alternating (s+2) n:ℝ)) atTop (𝓝 (aeval (Real.pi^2) P))) :
    P = alternatingLimitPolynomial s J c := by
  have hq : Transcendental ℚ Real.pi := Real.transcendental_rat_pi
  have h2 : Transcendental ℚ (Real.pi^2) := by
    have h := hq.aeval (X^2) (by simp) (by simp)
    have he : aeval Real.pi (X^2 : Polynomial ℚ) = Real.pi^2 := by
      rw [map_pow, aeval_X]
    exact he ▸ h
  exact (transcendental_iff_injective.mp h2) (tendsto_nhds_unique hp (alternatingLimitPolynomial_tendsto s J hJ c u hu))

/-- If the Apéry limit is a rational polynomial of degree D in π², the
exact G-function grade is 2D. The prefix denominator rate is 4D−1 for
positive D and is zero for D=0, on every tail. -/
theorem alternating_degree_growth (s J A : ℕ) (hJ : 2*J < s+1) (c : ℕ → ℚ) (hc : c J ≠ 0)
    (u : ℕ → ℚ) (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * alternatingCompanion (s+2) j n)
    (P : Polynomial ℚ)
    (hp : Tendsto (fun n : ℕ => (u n:ℝ)/(alternating (s+2) n:ℝ)) atTop (𝓝 (aeval (Real.pi^2) P))) :
    P = alternatingLimitPolynomial s J c ∧ IsRationalGFunction u ∧
      IsLeast {d | HasDenominatorGrade u d} (2*P.natDegree) ∧
      Tendsto (fun n : ℕ => Real.log (commonDenominator u A n)/n) atTop
        (𝓝 (if P.natDegree = 0 then 0 else 4*P.natDegree-1 : ℝ)) := by
  have hP := alternatingLimitPolynomial_unique s J (by omega) c u hu P hp
  have hd := alternatingLimitPolynomial_degree s J hJ c hc
  obtain ⟨h₁,h₂⟩ := alternating_gFunction_exact_grade (s+2) J (by omega) c hc u hu
  refine ⟨hP,h₁,?_,?_⟩
  · simpa only [hP,hd] using h₂
  · rw [hP,hd]
    by_cases h : J=0
    · subst J
      simp only [if_true]
      exact alternating_degree_zero_germ_growth (s+2) A (c 0) u (by simpa using hu)
    · rw [if_neg h]
      exact alternating_germ_denominator_growth (s+1) J A (by omega) hJ c hc u hu

end BinomialPowerSums.AperySpace
