import BinomialPowerSums.FifthFrobeniusBlock
import BinomialPowerSums.FifthCompanionOrder

/-!
# All rational Taylor solutions of the minimal fifth-power equation

The indicial polynomial at the Taylor point is 49 X^4. One constant
coefficient determines a solution without a recurrence hypothesis.
Normalizing transfers the result to every minimal seed annihilator.
-/

namespace BinomialPowerSums.FifthTaylorCriterion

open PowerSeries DifferentialBound DifferentialEquation Companions
open FifthLocal FifthFrobenius
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

/-- All initial indices are retained. -/
theorem coefficient_criterion (u : ℕ → ℚ) :
    RationalOperatorAnnihilates rationalOperator (mk u) ↔
      RegularSingular.action seedRows u = 0 := by
  rw [rationalOperatorAnnihilates_iff_of_clear rationalOperator 1
    (ordinaryPolynomials (K := ℚ)) one_ne_zero (fun _ => by simp [rationalOperator])]
  have he : (∑ i : Fin 5, (ordinaryPolynomials (K := ℚ) i : PowerSeries ℚ)*
      ((PowerSeries.derivative ℚ)^[i.val]) (mk u)) =
      (FormalLog.operator seedFallingCoefficients (mk u,0)).1 := by
    change _ = ∑ i : Fin 5, (seedFallingCoefficients i : PowerSeries ℚ)*
      (FormalLog.fallingTheta i.val (mk u,0)).1
    simp_rw [FormalLog.fallingTheta_taylor]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← Polynomial.coe_X, ← Polynomial.coe_pow,
      ← Polynomial.coe_mul, seed_falling_to_ordinary]
  rw [he]
  have hc : FormalLog.coefficients (mk u,0) = (u,0) := by
    ext n <;> simp [FormalLog.coefficients]
  have h := congrArg Prod.fst
    (FormalLog.operator_coefficients seedFallingCoefficients seedRows seed_rows_polynomial
      (mk u,0))
  rw [hc] at h
  change (fun n => coeff n (FormalLog.operator seedFallingCoefficients (mk u,0)).1) =
    RegularSingular.action seedRows u + RegularSingular.logCorrection seedRows 0 at h
  rw [map_zero,add_zero] at h
  rw [← h]
  constructor
  · intro hz
    funext n
    rw [hz]
    simp
  · intro hz
    ext n
    simpa using congrFun hz n

theorem rational_formal_solutions (u : ℕ → ℚ) :
    RationalOperatorAnnihilates rationalOperator (mk u) ↔
      ∀ n, u n = u 0 * (ordinary 5 n : ℚ) := by
  rw [coefficient_criterion]
  let v := u 0 • (fun n => (ordinary 5 n : ℚ))
  have hv : RegularSingular.action seedRows v = 0 := by
    rw [show v = u 0 • (fun n => (ordinary 5 n : ℚ)) from rfl,
      map_smul,seed_coefficient_equation,smul_zero]
  constructor
  · intro hu
    have h : u = v := by
      refine RegularSingular.eq_of_initial_of_action seedRows 1 ?_ ?_ (hu.trans hv.symm)
      · intro n hn
        simp [seedRows,Nat.ne_of_gt (show 0 < n by omega)]
      · intro n hn
        have : n = 0 := by omega
        simp [v,this]
    exact fun n => congrFun h n
  · intro hu
    exact (congrArg (RegularSingular.action seedRows) (show u = v from funext hu)).trans hv

private theorem scaled_annihilates_iff {m : ℕ} (P : Fin (m+1) → RatFunc ℚ)
    (a : RatFunc ℚ) (ha : a ≠ 0) (s : Series) :
    RationalOperatorAnnihilates (fun i => a * P i) s ↔
      RationalOperatorAnnihilates P s := by
  have hne : (a : LaurentSeries ℚ) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (RatFunc ℚ) (LaurentSeries ℚ))
      (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective).mpr ha
  simp only [RationalOperatorAnnihilates,map_mul,mul_assoc,← Finset.mul_sum,
    mul_eq_zero,hne,false_or]

theorem minimal_formal_solutions (P : Fin 5 → RatFunc ℚ)
    (hp : RationalOperatorAnnihilates P fifthSeries)
    (hl : P (Fin.last 4) ≠ 0) (u : ℕ → ℚ) :
    RationalOperatorAnnihilates P (mk u) ↔
      ∀ n, u n = u 0 * (ordinary 5 n : ℚ) := by
  let P₁ (i : Fin 5) := (P (Fin.last 4))⁻¹ * P i
  let Q₁ (i : Fin 5) := (rationalOperator (Fin.last 4))⁻¹ * rationalOperator i
  have hq := rationalOperator_leading_ne_zero
  have hp₁ : P₁ (Fin.last 4) = 1 ∧
      RationalOperatorAnnihilates P₁ fifthSeries :=
    ⟨inv_mul_cancel₀ hl,(scaled_annihilates_iff P _ (inv_ne_zero hl) _).mpr hp⟩
  have hq₁ : Q₁ (Fin.last 4) = 1 ∧
      RationalOperatorAnnihilates Q₁ fifthSeries :=
    ⟨inv_mul_cancel₀ hq,(scaled_annihilates_iff rationalOperator _ (inv_ne_zero hq) _).mpr
      rationalOperator_annihilates⟩
  have he : P₁ = Q₁ := (existsUnique_monic_of_least FifthSeedOrder.least_rational).unique hp₁ hq₁
  rw [← scaled_annihilates_iff P _ (inv_ne_zero hl),
    show (fun i => (P (Fin.last 4))⁻¹ * P i) = Q₁ from he]
  exact (scaled_annihilates_iff rationalOperator _ (inv_ne_zero hq) _).trans (rational_formal_solutions u)

/-- The input of the canonical criterion holds for every minimal operator. -/
theorem minimal_seedSolutionSpan (P : Fin 5 → RatFunc ℚ)
    (hp : RationalOperatorAnnihilates P fifthSeries) (hl : P (Fin.last 4) ≠ 0) :
    SeedSolutionSpan (fun j : Fin 3 => ordinaryCompanion 5 j.val) P 0 := by
  intro u
  rw [minimal_formal_solutions P hp hl]
  constructor
  · intro hu
    refine ⟨![u 0,0,0],?_,?_⟩
    · intro j hj
      fin_cases j
      · exact Nat.zero_le _
      · exact False.elim (hj rfl)
      · exact False.elim (hj rfl)
    · intro n
      simpa [Fin.sum_univ_three] using hu n
  · rintro ⟨c,hc,hu⟩
    have hc1 : c 1 = 0 := by
      by_contra hn
      have h := hc 1 hn
      norm_num at h
    have hc2 : c 2 = 0 := by
      by_contra hn
      have h := hc 2 hn
      norm_num at h
    have h0 : u 0 = c 0 := by
      simpa [Fin.sum_univ_three,hc1,hc2] using hu 0
    intro n
    simpa [Fin.sum_univ_three,hc1,hc2,h0] using hu n

theorem seedSolutionSpan :
    SeedSolutionSpan (fun j : Fin 3 => ordinaryCompanion 5 j.val) rationalOperator 0 :=
  minimal_seedSolutionSpan _ rationalOperator_annihilates rationalOperator_leading_ne_zero

end
end BinomialPowerSums.FifthTaylorCriterion
