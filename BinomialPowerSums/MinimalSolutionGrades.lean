import BinomialPowerSums.GermRates
import BinomialPowerSums.GFunctions
import BinomialPowerSums.MinimalArithmetic

/-! # Growth, G-functions and exact grade for all rational minimal-recurrence solutions -/

namespace BinomialPowerSums.MinimalArithmetic

open Filter Finset Topology Companions CompanionBasis FactorCriterion MinimalSolutionTransfer

private theorem last_coordinate {q : ℕ} (T : ℕ → ℕ → ℚ) (u : ℕ → ℚ)
    (hneq : ¬ ∀ᶠ n in atTop, u n = 0) (a : Fin q → ℚ)
    (ha : ∀ᶠ n in atTop, u n = ∑ j, a j * T j.val n) :
    ∃ J < q, ∃ c : ℕ → ℚ, c J ≠ 0 ∧ ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j*T j n := by
  let c (j : ℕ) := if h : j < q then a ⟨j,h⟩ else 0
  have hc : ∀ᶠ n in atTop, u n = ∑ j ∈ range q, c j * T j n := by
    filter_upwards [ha] with n hn
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [c] using hn
  have trim (m : ℕ) (h : ∀ᶠ n in atTop, u n = ∑ j ∈ range m, c j*T j n) :
      ∃ J < m, c J ≠ 0 ∧ ∀ᶠ n in atTop, u n = ∑ j ∈ range (J+1), c j*T j n := by
    induction m with
    | zero => exact (hneq (by simpa using h)).elim
    | succ m ih =>
      by_cases he : c m = 0
      · obtain ⟨J,hJ,hl,hu⟩ := ih (by simpa [sum_range_succ,he] using h)
        exact ⟨J,by omega,hl,hu⟩
      · exact ⟨m,by omega,he,h⟩
  obtain ⟨J,hJ,hn,hs⟩ := trim q hc
  exact ⟨J,hJ,c,hn,hs⟩

/-- Every nonzero rational solution of a least ordinary annihilator has a
highest companion index. This index determines its exact denominator grade
and its logarithmic growth on every tail. -/
theorem ordinary_grade_and_growth {s d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (BinomialPowerSums.ordinary (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n => (BinomialPowerSums.ordinary (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n => (u n : ℂ))) (hn : ¬ ∀ᶠ n in atTop, u n = 0) :
    ∃ J < ((s+1)+1)/2, (∃ c : ℕ → ℚ, c J ≠ 0 ∧ ∀ᶠ n in atTop,
      u n = ∑ j ∈ range (J+1), c j * ordinaryCompanion (s+1) j n) ∧
      IsRationalGFunction u ∧ IsLeast {t | HasDenominatorGrade u t} (2*J) ∧ ∀ A,
      Tendsto (fun n : ℕ ↦ Real.log (commonDenominator u A n)/n) atTop (𝓝 (2*J : ℝ)) := by
  obtain ⟨M,hM,h⟩ := clear_operator Q
  have hs := ordinary_mem_span M ((hM (Fin.last d)).mpr hl) hm ((h _).mpr hf) ((h _).mpr hu)
  obtain ⟨a,ha,_⟩ := rational_coordinates _ u (ordinaryCompanion_linearIndependent s _) hs
  obtain ⟨J,hJ,c,hc,he⟩ := last_coordinate _ u hn a ha
  obtain ⟨hg,hg'⟩ := ordinary_gFunction_exact_grade (s+1) J (by omega) c hc u he
  exact ⟨J,hJ,⟨c,hc,he⟩,hg,hg',fun A ↦ ordinary_germ_denominator_growth (s+1) J A (by omega) c hc u he⟩

/-- The alternating rate separates index zero from the higher indices;
the exact grade has the same formula in both families. -/
theorem alternating_grade_and_growth {s d : ℕ} (hs : 0 < s) (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (BinomialPowerSums.alternating (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n => (BinomialPowerSums.alternating (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n => (u n : ℂ))) (hn : ¬ ∀ᶠ n in atTop, u n = 0) :
    ∃ J < (s+1)/2, (∃ c : ℕ → ℚ, c J ≠ 0 ∧ ∀ᶠ n in atTop,
      u n = ∑ j ∈ range (J+1), c j * alternatingCompanion (s+1) j n) ∧
      IsRationalGFunction u ∧ IsLeast {t | HasDenominatorGrade u t} (2*J) ∧ ∀ A,
      Tendsto (fun n : ℕ ↦ Real.log (commonDenominator u A n)/n) atTop
        (𝓝 (if J=0 then 0 else 4*J-1 : ℝ)) := by
  obtain ⟨M,hM,h⟩ := clear_operator Q
  have hspan := alternating_mem_span hs M ((hM (Fin.last d)).mpr hl) hm ((h _).mpr hf) ((h _).mpr hu)
  obtain ⟨a,ha,_⟩ := rational_coordinates _ u (alternatingCompanion_linearIndependent s) hspan
  obtain ⟨J,hJ,c,hc,he⟩ := last_coordinate _ u hn a ha
  obtain ⟨hg,hg'⟩ := alternating_gFunction_exact_grade (s+1) J (by omega) c hc u he
  refine ⟨J,hJ,⟨c,hc,he⟩,hg,hg',fun A ↦ ?_⟩
  by_cases hj : J=0
  · subst J
    simp only [ite_true]
    apply alternating_degree_zero_germ_growth (s+1) A (c 0) u
    simpa using he
  · rw [if_neg hj]
    exact alternating_germ_denominator_growth s J A (by omega) (by omega) c hc u he

end BinomialPowerSums.MinimalArithmetic
