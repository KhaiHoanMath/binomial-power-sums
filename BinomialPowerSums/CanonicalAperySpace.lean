import BinomialPowerSums.AperyDegree
import BinomialPowerSums.LindemannTheorem

/-! # The canonical Apéry isomorphism and its arithmetic degree theorem -/

namespace BinomialPowerSums.AperySpace

open Filter Finset Companions Polynomial
open scoped Topology

/-- The ordinary Apéry limit identifies rational companion germs with the
rational span of the corresponding even powers of π. -/
noncomputable def ordinaryLimitEquiv (s q : ℕ) :
    (companionGerm s q).range ≃ₗ[ℚ] periodSpace q :=
  ordinaryAperyEquiv Real.transcendental_pi s q

theorem ordinaryLimitEquiv_tendsto (s q : ℕ)
    (u : ℕ → ℚ) (hu : (u : Germ (atTop : Filter ℕ) ℚ) ∈ (companionGerm s q).range) :
    Tendsto (fun n : ℕ => (u n:ℝ)/(ordinary (s+1) n:ℝ)) atTop
      (𝓝 ((ordinaryLimitEquiv s q ⟨u,hu⟩ : periodSpace q):ℝ)) :=
  ordinaryAperyEquiv_tendsto Real.transcendental_pi s q u hu

/-- The degree of the unique limit polynomial determines the G-function
grade and growth of every common denominator on a tail. -/
theorem ordinary_degree_growth (s J A : ℕ) (hJ : 2*J < s+1) (c : ℕ → ℚ) (hc : c J ≠ 0)
    (u : ℕ → ℚ) (hu : ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j * ordinaryCompanion (s+1) j n)
    (P : Polynomial ℚ)
    (hp : Tendsto (fun n : ℕ => (u n:ℝ)/(ordinary (s+1) n:ℝ)) atTop (𝓝 (aeval (Real.pi^2) P))) :
    P = limitPolynomial s J c ∧ IsRationalGFunction u ∧
      IsLeast {d | HasDenominatorGrade u d} (2*P.natDegree) ∧
      Tendsto (fun n : ℕ => Real.log (commonDenominator u A n)/n) atTop (𝓝 (2*P.natDegree:ℝ)) :=
  ⟨limitPolynomial_unique Real.transcendental_pi s J c u hu P hp,
    ordinary_growth_grade_of_limit Real.transcendental_pi s J A hJ c hc u hu P hp⟩

end BinomialPowerSums.AperySpace
