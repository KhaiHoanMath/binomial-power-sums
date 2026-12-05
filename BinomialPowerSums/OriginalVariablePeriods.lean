import BinomialPowerSums.AlternatingRegularPeriod
import BinomialPowerSums.MinimalRationalPeriods

/-! # Periods in the original variable for rational alternating solutions

For a rational combination of alternating companions, the even descent for
each companion gives regular rational integrands on its torus and cube.
A finite change in the sequence adds one rational polynomial to their sum.
All witnesses are chosen uniformly on the same disk in the generating variable.
-/

namespace BinomialPowerSums.HarmonicPeriods

open Finset Filter MeasureTheory TorusSymbol Companions FactorCriterion MinimalSolutionTransfer CompanionBasis

noncomputable section

/-- The generating series in `z` is a rational polynomial plus a finite sum
of rational periods. For the companion of index `j` each cube has dimension
`2*j`, and every denominator is nonzero on the entire closed chain. -/
def HasOriginalVariablePeriodsOn {q : ℕ} (s : ℕ) (a : Fin q → ℚ) (u : ℕ → ℚ)
    (growth : ℝ) : Prop :=
  ∃ (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
    (A B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → Polynomial (SignedCoefficients (Block e)))
    (p : Polynomial ℚ),
    (∀ j, ∀ e ∈ (P j).support, (∑ i : Block e, (i.1.val.2 + 1)) = 2 * j.val) ∧
    ∀ z : ℂ, growth * ‖z‖ < 1 →
      (∀ j, ∀ e ∈ (P j).support, ∀ x,
        (∀ i k, x.2 i k ∈ Set.Icc (0 : ℝ) 1) → evaluateOnChain s e (B j e) z x ≠ 0) ∧
      HasSum (fun n : ℕ ↦ (u n : ℂ) * z^n)
        (Polynomial.aeval z p + ∑ j, (a j : ℂ) * ∑ e ∈ (P j).support,
          (((P j).coeff e : ℚ) : ℂ) *
            ∫ x, evaluateOnChain s e (A j e) z x / evaluateOnChain s e (B j e) z x
              ∂(torusHaar (Fin s)).prod (blockMeasure e))

/-- The disk in the original parameter for the alternating family. -/
def HasOriginalVariablePeriods {q : ℕ} (s : ℕ) (a : Fin q → ℚ) (u : ℕ → ℚ) : Prop :=
  HasOriginalVariablePeriodsOn s a u (((2 : ℝ) ^ (s+1)) ^ 2)

theorem HasOriginalVariablePeriodsOn.mono {q s : ℕ} {a : Fin q → ℚ} {u : ℕ → ℚ} {g G : ℝ}
    (h : HasOriginalVariablePeriodsOn s a u g) (hle : g ≤ G) :
    HasOriginalVariablePeriodsOn s a u G := by
  obtain ⟨P,A,B,p,hd,H⟩ := h
  exact ⟨P,A,B,p,hd,fun z hz ↦ H z ((mul_le_mul_of_nonneg_right hle (norm_nonneg z)).trans_lt hz)⟩

/-- Every eventually equal representative of the given rational companion
combination has a period representation in the original generating variable. -/
theorem alternating_original_variable_periods_of_eventual_combination {q : ℕ} (s : ℕ)
    (a : Fin q → ℚ) (u : ℕ → ℚ)
    (h : ∀ᶠ n in atTop, u n = ∑ j, a j * alternatingCompanion (s+1) j.val n) :
    HasOriginalVariablePeriods s a u := by
  classical
  choose P A B hdim hperiod using fun j : Fin q ↦ alternating_original_variable_period s j.val
  obtain ⟨p,hp⟩ := polynomial_correction h
  refine ⟨P,A,B,p,hdim,fun z hz ↦ ⟨fun j ↦ (hperiod j z hz).1, ?_⟩⟩
  apply hp
  have hsum := hasSum_sum (s := (univ : Finset (Fin q)))
    (fun j _ ↦ ((hperiod j z hz).2).mul_left (a j : ℂ))
  apply hsum.congr_fun
  intro n
  simp only [Rat.cast_sum, Rat.cast_mul, sum_mul, mul_assoc]

/-- Every rational representative of a solution of a least alternating
recurrence has rational companion coordinates and their original-variable
period representation, including the polynomial for its initial values. -/
theorem alternating_minimal_original_variable_periods {s d : ℕ} (hs : 0 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    ∃ a : Fin ((s+1)/2) → ℚ,
      (∀ᶠ n in atTop, u n = ∑ j, a j * alternatingCompanion (s+1) j.val n) ∧
      HasOriginalVariablePeriods s a u := by
  obtain ⟨M,hM,h⟩ := clear_operator Q
  have hspan := alternating_mem_span hs M ((hM (Fin.last d)).mpr hl) hm ((h _).mpr hf) ((h _).mpr hu)
  obtain ⟨a,ha,_⟩ := rational_coordinates _ u (alternatingCompanion_linearIndependent s) hspan
  exact ⟨a,ha,alternating_original_variable_periods_of_eventual_combination s a u ha⟩

end
end BinomialPowerSums.HarmonicPeriods
