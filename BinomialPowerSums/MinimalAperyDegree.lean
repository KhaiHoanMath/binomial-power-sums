import BinomialPowerSums.AlternatingAperyDegree
import BinomialPowerSums.MinimalSolutionGrades

/-! # The degree theorem on the solution germs of any least annihilator -/

namespace BinomialPowerSums.AperySpace

open Filter Finset Companions Polynomial FactorCriterion
open scoped Topology

/-- Every nonzero rational solution germ of a least ordinary recurrence has
a unique rational Apéry polynomial. Its degree is the highest companion
index and determines both arithmetic growth invariants. -/
theorem ordinary_minimal_degree_growth {s d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (ordinary (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n => (ordinary (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n => (u n:ℂ))) (hn : ¬ ∀ᶠ n in atTop, u n = 0) :
    ∃ P : Polynomial ℚ, P ≠ 0 ∧ P.natDegree < (s+2)/2 ∧
      (∀ R : Polynomial ℚ, Tendsto (fun n : ℕ => (u n:ℝ)/(ordinary (s+1) n:ℝ)) atTop
        (𝓝 (aeval (Real.pi^2) R)) ↔ R = P) ∧ IsRationalGFunction u ∧
      IsLeast {t | HasDenominatorGrade u t} (2*P.natDegree) ∧ ∀ A,
        Tendsto (fun n : ℕ => Real.log (commonDenominator u A n)/n) atTop (𝓝 (2*P.natDegree:ℝ)) := by
  obtain ⟨J,hJ,⟨c,hc,he⟩,hg,hd,hg'⟩ := MinimalArithmetic.ordinary_grade_and_growth Q hl hm hf u hu hn
  have hdeg := limitPolynomial_degree s J c hc
  refine ⟨limitPolynomial s J c,?_,hdeg.trans_lt hJ,fun R => ⟨?_,?_⟩,hg,by simpa only [hdeg] using hd,fun A => by simpa only [hdeg] using hg' A⟩
  · intro hz
    have h := congrArg (fun p : Polynomial ℚ => p.coeff J) hz
    simp [limitPolynomial,finsetSum_coeff,coeff_monomial,hc,(AperyConstants.phi_pos s J).ne'] at h
  · exact limitPolynomial_unique Real.transcendental_pi s J c u he R
  · rintro rfl
    exact limitPolynomial_tendsto s J c u he

/-- Every nonzero rational solution germ of a least alternating recurrence
has a unique rational Apéry polynomial of degree D. Its G-function grade
is 2D and its denominator rate on every tail is 4D−1 for D>0, or zero for D=0. -/
theorem alternating_minimal_degree_growth {s d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (alternating (s+2) n : ℂ)) d)
    (hf : Ann Q (fun n => (alternating (s+2) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n => (u n:ℂ))) (hn : ¬ ∀ᶠ n in atTop, u n = 0) :
    ∃ P : Polynomial ℚ, P ≠ 0 ∧ P.natDegree < (s+2)/2 ∧
      (∀ R : Polynomial ℚ, Tendsto (fun n : ℕ => (u n:ℝ)/(alternating (s+2) n:ℝ)) atTop
        (𝓝 (aeval (Real.pi^2) R)) ↔ R = P) ∧ IsRationalGFunction u ∧
      IsLeast {t | HasDenominatorGrade u t} (2*P.natDegree) ∧ ∀ A,
        Tendsto (fun n : ℕ => Real.log (commonDenominator u A n)/n) atTop
          (𝓝 (if P.natDegree=0 then 0 else 4*P.natDegree-1 : ℝ)) := by
  obtain ⟨J,hJ,⟨c,hc,he⟩,hg,hd,hg'⟩ := MinimalArithmetic.alternating_grade_and_growth
    (s:=s+1) (by omega) Q hl hm hf u hu hn
  have hr : 2*J < s+1 := by omega
  have hdeg := alternatingLimitPolynomial_degree s J hr c hc
  refine ⟨alternatingLimitPolynomial s J c,?_,hdeg.trans_lt hJ,fun R => ⟨?_,?_⟩,hg,by simpa only [hdeg] using hd,fun A => by simpa only [hdeg] using hg' A⟩
  · intro hz
    have h := congrArg (fun p : Polynomial ℚ => p.coeff J) hz
    simp [alternatingLimitPolynomial,finsetSum_coeff,coeff_monomial,hc,(AperyConstants.beta_pos s J hr).ne'] at h
  · exact alternatingLimitPolynomial_unique s J (by omega) c u he R
  · rintro rfl
    exact alternatingLimitPolynomial_tendsto s J (by omega) c u he

end BinomialPowerSums.AperySpace
