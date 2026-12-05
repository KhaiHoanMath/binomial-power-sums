import BinomialPowerSums.OriginalVariablePeriods

/-! # Ordinary period integrands in the generating parameter

The ordinary block requires only the specialization ((zU,zW)). The
resulting numerator and denominator use exactly the coefficient ring and
compact integration chain of the alternating construction. The ordinary
convergence condition is (2^{s+1}|z|<1).
-/

namespace BinomialPowerSums.HarmonicPeriods

open Finset Filter MeasureTheory TorusSymbol Companions FactorCriterion MinimalSolutionTransfer CompanionBasis
open scoped ComplexConjugate

noncomputable section

/-- The two torus variables of the regular pair both carry the generating
parameter with positive sign. -/
def ordinaryLift {κ : Type*} : PeriodPolynomial κ →+* Polynomial (SignedCoefficients κ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.rename Sum.inl).toRingHom)
    (fun b ↦ Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inr b)))

theorem eval_ordinaryLift {κ : Type*} (v : κ → ℝ) (U W z : ℂ) (p : PeriodPolynomial κ) :
    Polynomial.eval₂ (signedEval v U W) z (ordinaryLift p) = evaluate v (z*U) (z*W) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ordinaryLift, evaluate, signedEval, MvPolynomial.eval₂Hom_rename]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.eval₂_mul, hp]
    apply congrArg (fun w : ℂ ↦ _ * w)
    cases j <;> simp [ordinaryLift, signedEval, evaluate] <;> exact mul_comm _ _

/-- An ordinary block is an integral of a polynomial fraction in the
original variable, with nonvanishing denominator throughout the closed chain. -/
theorem ordinary_regular_block (e : (Bool × ℕ) →₀ ℕ) :
    ∃ A B : Polynomial (SignedCoefficients (Block e)), ∀ (s : ℕ) (z : ℂ),
      (2:ℝ)^(s+1)*‖z‖ < 1 →
      (∀ x : (Fin s → UnitAddCircle) × ((i : Block e) → Fin (i.1.val.2+1) → ℝ),
        (∀ i k, x.2 i k ∈ Set.Icc (0:ℝ) 1) → evaluateOnChain s e B z x ≠ 0) ∧
      (∫ x, evaluateOnChain s e A z x / evaluateOnChain s e B z x
        ∂(torusHaar (Fin s)).prod (blockMeasure e)) = rationalBlockPeriod s e z z := by
  let pq := regularPair (taggedBlocks e)
  refine ⟨ordinaryLift pq.1, ordinaryLift pq.2, fun s z hz ↦ ?_⟩
  have hsmall : (2:ℝ)^s * (‖z‖ + ‖z‖) < 1 := by rwa [← two_mul, ← mul_assoc, ← pow_succ]
  simp only [evaluateOnChain, eval_ordinaryLift]
  exact ⟨fun x hx ↦ regularBlockKernel_den_ne_zero e _ _ x.2
    ((norm_torus_arguments_le s z z x.1).trans_lt hsmall) hx, rfl⟩

/-- The generating function of each ordinary companion has rational-period
witnesses valid uniformly on the ordinary convergence disk. -/
theorem ordinary_original_variable_period (s j : ℕ) :
    ∃ (P : MvPolynomial (Bool×ℕ) ℚ)
      (A B : (e : (Bool×ℕ) →₀ ℕ) → Polynomial (SignedCoefficients (Block e))),
      (∀ e ∈ P.support, (∑ i : Block e, (i.1.val.2+1)) = 2*j) ∧
      ∀ z : ℂ, (2:ℝ)^(s+1) * ‖z‖ < 1 →
      (∀ e ∈ P.support, ∀ x : (Fin s → UnitAddCircle) × ((i : Block e) → Fin (i.1.val.2+1) → ℝ),
        (∀ i k, x.2 i k ∈ Set.Icc (0:ℝ) 1) → evaluateOnChain s e (B e) z x ≠ 0) ∧
      HasSum (fun n : ℕ ↦ (ordinaryCompanion (s+1) j n : ℂ)*z^n)
        (∑ e ∈ P.support, ((P.coeff e : ℚ) : ℂ) *
          ∫ x, evaluateOnChain s e (A e) z x / evaluateOnChain s e (B e) z x
            ∂(torusHaar (Fin s)).prod (blockMeasure e)) := by
  classical
  obtain ⟨P, _, hd, H⟩ := companion_rational_periods s j
  choose A B hAB using ordinary_regular_block
  refine ⟨P, A, B, hd, fun z hz ↦ ⟨fun e _ ↦ (hAB e s z hz).1, ?_⟩⟩
  simpa only [fun e ↦ (hAB e s z hz).2] using (H z hz).1

/-- A finite change in a rational combination contributes exactly its
polynomial correction to the ordinary generating function. -/
theorem ordinary_original_variable_periods_of_eventual_combination {q : ℕ} (s : ℕ)
    (a : Fin q → ℚ) (u : ℕ → ℚ)
    (h : ∀ᶠ n in atTop, u n = ∑ j, a j * ordinaryCompanion (s+1) j.val n) :
    HasOriginalVariablePeriodsOn s a u ((2:ℝ)^(s+1)) := by
  classical
  choose P A B hdim hperiod using fun j : Fin q ↦ ordinary_original_variable_period s j.val
  obtain ⟨p,hp⟩ := polynomial_correction h
  refine ⟨P,A,B,p,hdim,fun z hz ↦ ⟨fun j ↦ (hperiod j z hz).1, ?_⟩⟩
  apply hp
  have hsum := hasSum_sum (s := (univ : Finset (Fin q)))
    (fun j _ ↦ ((hperiod j z hz).2).mul_left (a j : ℂ))
  apply hsum.congr_fun
  intro n
  simp only [Rat.cast_sum, Rat.cast_mul, sum_mul, mul_assoc]

/-- Every rational representative of a least ordinary recurrence has
regular rational periods on the full ordinary disk. -/
theorem ordinary_minimal_original_variable_periods {s d : ℕ}
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    ∃ a : Fin (((s+1)+1)/2) → ℚ,
      (∀ᶠ n in atTop, u n = ∑ j, a j * ordinaryCompanion (s+1) j.val n) ∧
      HasOriginalVariablePeriodsOn s a u ((2:ℝ)^(s+1)) := by
  obtain ⟨M,hM,h⟩ := clear_operator Q
  have hspan := ordinary_mem_span M ((hM (Fin.last d)).mpr hl) hm ((h _).mpr hf) ((h _).mpr hu)
  obtain ⟨a,ha,_⟩ := rational_coordinates _ u (ordinaryCompanion_linearIndependent s _) hspan
  exact ⟨a,ha,ordinary_original_variable_periods_of_eventual_combination s a u ha⟩

/-- Restriction of ordinary period witnesses to the common disk on which the
signed and ordinary constructions can be used together. -/
theorem HasOriginalVariablePeriodsOn.ordinary_common_disk {q s : ℕ} {a : Fin q → ℚ} {u : ℕ → ℚ}
    (h : HasOriginalVariablePeriodsOn s a u ((2:ℝ)^(s+1))) : HasOriginalVariablePeriods s a u := by
  apply h.mono
  rw [sq]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

end
end BinomialPowerSums.HarmonicPeriods
