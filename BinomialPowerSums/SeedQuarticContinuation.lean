import BinomialPowerSums.QuarticMonodromy
import BinomialPowerSums.InhomogeneousConsequences

/-! # The exact homogeneous criterion for ordinary quartic representatives

The actual ordinary quartic minimal equation has only one formal Taylor
solution for each prescribed constant coefficient. Its rational formal
solution space is therefore the span of the seed, so the `SeedSolutionSpan`
input is discharged at exponent four. Every nonzero rational recurrence
representative has exact differential order three if it is an exact scalar
seed, and four otherwise, including arbitrary finite-prefix changes.
-/

namespace BinomialPowerSums.SeedQuarticContinuation

open PowerSeries DifferentialBound DifferentialEquation Companions
open Filter FactorCriterion OreProduct AperySpace CompanionJets
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "Q" => QuarticJet.Frobenius.rationalOperator
local notation "F" => QuarticJet.Frobenius.equation
local notation "f₀" => QuarticJet.f₀

private theorem equation_coeff_one (s : ℂ⟦X⟧) :
    coeff 1 (F s) = coeff 1 s - 2 * constantCoeff s := by
  simp only [QuarticJet.Frobenius.equation,map_sub,map_add,coeff_succ_X_mul,
    coeff_C_mul,QuarticJet.Frobenius.coeff_theta,
    coeff_zero_eq_constantCoeff_apply]
  norm_num

private theorem equation_coeff_step (s : ℂ⟦X⟧) (n : ℕ) :
    coeff (n+2) (F s) =
      ((n:ℂ)+2)^3 * coeff (n+2) s -
      (12*((n:ℂ)+1)^3 + 18*((n:ℂ)+1)^2 + 10*((n:ℂ)+1) + 2) * coeff (n+1) s -
      (64*(n:ℂ)^3 + 192*(n:ℂ)^2 + 188*(n:ℂ) + 60) * coeff n s := by
  simp only [QuarticJet.Frobenius.equation,map_sub,map_add,coeff_succ_X_mul,
    coeff_C_mul,QuarticJet.Frobenius.coeff_theta,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

/-- Every complex Taylor solution of the actual quartic equation is its
constant coefficient times the seed. No convergence hypothesis is needed. -/
theorem formal_solution_eq_seed (s : ℂ⟦X⟧) (hs : F s = 0) :
    s = C (constantCoeff s) * f₀ := by
  have hseed := QuarticJet.Frobenius.seed_equation
  have he (n : ℕ) : coeff n s = constantCoeff s * coeff n f₀ := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp
      | 1 =>
        have hv := congrArg (coeff 1) hs
        rw [equation_coeff_one,map_zero] at hv
        have hf := congrArg (coeff 1) hseed
        rw [equation_coeff_one,map_zero,QuarticJet.cf] at hf
        linear_combination hv - constantCoeff s * hf
      | n+2 =>
        have hv := congrArg (coeff (n+2)) hs
        rw [equation_coeff_step,map_zero] at hv
        have hf := congrArg (coeff (n+2)) hseed
        rw [equation_coeff_step,map_zero] at hf
        rw [ih n (by omega),ih (n+1) (by omega)] at hv
        have hn : ((n:ℂ)+2)^3 ≠ 0 :=
          pow_ne_zero _ (by exact_mod_cast (show n+2 ≠ 0 by omega))
        apply mul_left_cancel₀ hn
        linear_combination hv - constantCoeff s * hf
  ext n
  simpa only [coeff_C_mul] using he n

private theorem complex_derivatives (s : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.map (Rat.castHom ℂ) ((derivative ℚ)^[n] s) =
      (derivative ℂ)^[n] (PowerSeries.map (Rat.castHom ℂ) s) := by
  ext k
  simp only [coeff_map,coeff_iterate_derivative,map_mul,map_natCast]

private theorem equation_derivatives (s : ℂ⟦X⟧) :
    F s = -(2*X+60*X^2)*s + X*(1-40*X-444*X^2)*derivative ℂ s +
      3*X^2*(1-18*X-128*X^2)*derivative ℂ (derivative ℂ s) +
      X^3*(1-12*X-64*X^2)*derivative ℂ (derivative ℂ (derivative ℂ s)) := by
  simp only [QuarticJet.Frobenius.equation,QuarticJet.Frobenius.theta,
    Derivation.leibniz,map_add,derivative_X,smul_eq_mul,mul_one,map_ofNat]
  ring

private theorem rationalOperator_iff (s : ℚ⟦X⟧) :
    RationalOperatorAnnihilates Q s ↔ F (PowerSeries.map (Rat.castHom ℂ) s) = 0 := by
  rw [rationalOperatorAnnihilates_iff_of_clear Q 1
    QuarticJet.Frobenius.polynomialOperator one_ne_zero
    (fun _ => by simp [QuarticJet.Frobenius.rationalOperator])]
  rw [← map_eq_zero_iff (PowerSeries.map (Rat.castHom ℂ))
    (PowerSeries.map_injective _ (Rat.castHom ℂ).injective)]
  rw [Fin.sum_univ_four]
  simp only [map_add,map_mul,complex_derivatives,← Polynomial.polynomial_map_coe]
  rw [equation_derivatives]
  simp only [QuarticJet.Frobenius.polynomialOperator,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Fin.val_zero,Fin.val_one,show (2:Fin 4).val = 2 from rfl,
    show (3:Fin 4).val = 3 from rfl,Function.iterate_succ_apply',
    Function.iterate_zero_apply,Polynomial.map_neg,Polynomial.map_add,
    Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,
    Polynomial.map_one,Polynomial.map_X,Polynomial.coe_neg,Polynomial.coe_add,
    Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_one,
    Polynomial.coe_X]
  norm_num

private theorem scalar_operator {m : ℕ} (P : Fin (m+1) → RatFunc ℚ)
    (a : ℚ) (s : Series) :
    operatorValue P (C a * s) =
      (HahnSeries.ofPowerSeries ℤ ℚ (C a)) * operatorValue P s := by
  have hd (k : ℕ) : ((derivative ℚ)^[k]) (C a * s) = C a * ((derivative ℚ)^[k]) s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply',ih,Derivation.leibniz,
        derivative_C,smul_eq_mul,mul_zero,add_zero]
  simp only [operatorValue,hd,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The actual ordinary quartic equation has exactly the rational scalar
multiples of the seed as its rational formal Taylor solutions. -/
theorem rational_formal_solutions (u : ℕ → ℚ) :
    RationalOperatorAnnihilates Q (mk u) ↔
      ∀ n, u n = u 0 * (ordinary 4 n : ℚ) := by
  constructor
  · intro hu
    have h := formal_solution_eq_seed _ ((rationalOperator_iff _).mp hu)
    intro n
    have hn := congrArg (coeff n) h
    have h0 : constantCoeff (PowerSeries.map (Rat.castHom ℂ) (mk u)) = (u 0:ℂ) := rfl
    simp only [coeff_map,coeff_mk,coeff_C_mul,QuarticJet.f₀,h0] at hn
    change (u n:ℂ) = (u 0:ℂ) * (ordinary 4 n:ℂ) at hn
    exact_mod_cast hn
  · intro hu
    have he : mk u = C (u 0) * mk QuarticJet.primary := by
      ext n
      simpa only [coeff_mk,coeff_C_mul] using hu n
    change operatorValue Q (mk u) = 0
    rw [he,scalar_operator,show operatorValue Q (mk QuarticJet.primary) = 0 from
      QuarticJet.Frobenius.rationalOperator_annihilates,mul_zero]

/-- The formal solution-space hypothesis from the general canonical
criterion is unconditional for the actual ordinary quartic operator. -/
theorem seedSolutionSpan :
    SeedSolutionSpan (fun j : Fin 2 => ordinaryCompanion 4 j.val) Q 0 := by
  intro u
  rw [rational_formal_solutions]
  constructor
  · intro hu
    refine ⟨![u 0,0],?_,?_⟩
    · intro j hj
      fin_cases j
      · exact Nat.zero_le _
      · exact False.elim (hj rfl)
    · intro n
      simpa [Fin.sum_univ_two] using hu n
  · rintro ⟨c,hc,hu⟩
    have hc1 : c 1 = 0 := by
      by_contra hn
      have h := hc 1 hn
      norm_num at h
    have h0 : u 0 = c 0 := by
      simpa [Fin.sum_univ_two,hc1] using hu 0
    intro n
    simpa [Fin.sum_univ_two,hc1,h0] using hu n

private theorem scaled_annihilates_iff {m : ℕ} (P : Fin (m+1) → RatFunc ℚ)
    (a : RatFunc ℚ) (ha : a ≠ 0) (s : Series) :
    RationalOperatorAnnihilates (fun i => a * P i) s ↔
      RationalOperatorAnnihilates P s := by
  have hne : (a : LaurentSeries ℚ) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (RatFunc ℚ) (LaurentSeries ℚ))
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective).mpr ha
  simp only [RationalOperatorAnnihilates,map_mul,mul_assoc,← Finset.mul_sum,
    mul_eq_zero,hne,false_or]

/-- The scalar formal-solution criterion holds for any nonzero leading
coefficient normalization of the actual least-order quartic equation. -/
theorem minimal_formal_solutions (P : Fin 4 → RatFunc ℚ)
    (hp : RationalOperatorAnnihilates P (mk QuarticJet.primary))
    (hl : P (Fin.last 3) ≠ 0) (u : ℕ → ℚ) :
    RationalOperatorAnnihilates P (mk u) ↔
      ∀ n, u n = u 0 * (ordinary 4 n : ℚ) := by
  let P₁ (i : Fin 4) := (P (Fin.last 3))⁻¹ * P i
  let Q₁ (i : Fin 4) := (Q (Fin.last 3))⁻¹ * Q i
  have hq := QuarticJet.Frobenius.rationalOperator_leading_ne_zero
  have hp₁ : P₁ (Fin.last 3) = 1 ∧
      RationalOperatorAnnihilates P₁ (mk QuarticJet.primary) :=
    ⟨inv_mul_cancel₀ hl,(scaled_annihilates_iff P _ (inv_ne_zero hl) _).mpr hp⟩
  have hq₁ : Q₁ (Fin.last 3) = 1 ∧
      RationalOperatorAnnihilates Q₁ (mk QuarticJet.primary) :=
    ⟨inv_mul_cancel₀ hq,(scaled_annihilates_iff Q _ (inv_ne_zero hq) _).mpr
      QuarticJet.Frobenius.rationalOperator_annihilates⟩
  have he : P₁ = Q₁ := (existsUnique_monic_of_least QuarticJet.least_rational).unique hp₁ hq₁
  rw [← scaled_annihilates_iff P _ (inv_ne_zero hl),
    show (fun i => (P (Fin.last 3))⁻¹ * P i) = Q₁ from he]
  exact (scaled_annihilates_iff Q _ (inv_ne_zero hq) _).trans (rational_formal_solutions u)

/-- Vanishing of the rational output is equivalent to being the exact
scalar seed, including all exceptional initial coefficients. -/
theorem zero_iff_scalar {u : ℕ → ℚ} {μ : ℕ}
    {L : Fin (μ+1) → RatFunc ℚ} {z : RatFunc ℚ}
    (h : InhomogeneousFormula (mk QuarticJet.primary) (mk u) μ L z) :
    z = 0 ↔ ∀ n, u n = u 0 * (ordinary 4 n : ℚ) := by
  have hμ : μ = 3 := h.seedOrder.unique QuarticJet.least_rational
  subst μ
  have hsol := minimal_formal_solutions L h.seedEquation
    (h.seedMonic ▸ one_ne_zero) u
  constructor
  · intro hz
    exact hsol.mp (h.homogeneous hz).2
  · intro hu
    have hz : operatorValue L (mk u) = 0 := hsol.mpr hu
    apply (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective
    simpa only [map_zero] using h.residual.symm.trans hz

private theorem representative_formula (u : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ (Label.ordinary 1).solutions)
    (hn : ¬∀ᶠ n in atTop, u n = 0) :
    ∃ μ L z, InhomogeneousFormula (mk QuarticJet.primary) (mk u) μ L z := by
  let f := Label.ordinary 1
  have hm : HasLeastRecurrenceOrder f.source f.width := ordinary_least_order 4 (by decide)
  obtain ⟨P,_,hd,N,h⟩ := hm.1
  let R := ofPolynomial f.width P
  have hl : R (Fin.last f.width) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hd
  have hf : Ann R f.source :=
    (ann_ofPolynomial_iff _ P _).mpr (eventually_atTop.mpr ⟨N,h⟩)
  have ha : Ann R (fun n => (u n:ℂ)) :=
    (mem_rationalSolutions R u).mp (by rw [f.solution_space R hl hf]; exact hu)
  exact ordinary_inhomogeneous_formula (r := 4) (by decide) R hl hm hf u ha hn

/-- Every nonzero rational quartic recurrence representative has exact
order three precisely when it is an exact scalar seed, and four otherwise. -/
theorem representative_least_rational (u : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ (Label.ordinary 1).solutions)
    (hn : ¬∀ᶠ n in atTop, u n = 0) :
    IsLeast {k | HasRationalOrderAtMost k (mk u)}
      (if ∀ n, u n = u 0 * (ordinary 4 n : ℚ) then 3 else 4) := by
  obtain ⟨μ,L,z,h⟩ := representative_formula u hu hn
  have hμ : μ = 3 := h.seedOrder.unique QuarticJet.least_rational
  by_cases hs : ∀ n, u n = u 0 * (ordinary 4 n : ℚ)
  · rw [if_pos hs]
    simpa only [hμ] using (h.homogeneous ((zero_iff_scalar h).mpr hs)).1
  · rw [if_neg hs]
    simpa only [hμ] using (h.inhomogeneous (fun hz => hs ((zero_iff_scalar h).mp hz))).1

/-- The complete ordinary quartic representative classification is
unchanged after extending constants from ℚ to ℂ. -/
theorem representative_least_complex (u : ℕ → ℚ)
    (hu : (u : SequenceGerm) ∈ (Label.ordinary 1).solutions)
    (hn : ¬∀ᶠ n in atTop, u n = 0) :
    IsLeast {k | HasComplexOrderAtMost k (mk u)}
      (if ∀ n, u n = u 0 * (ordinary 4 n : ℚ) then 3 else 4) :=
  (least_complex_order_iff _ _).mpr (representative_least_rational u hu hn)

end
end BinomialPowerSums.SeedQuarticContinuation
