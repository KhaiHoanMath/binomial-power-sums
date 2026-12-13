import BinomialPowerSums.FifthFrobeniusCoefficients
import BinomialPowerSums.QuarticMonodromy
import BinomialPowerSums.FifthSeedOrder

/-! # A length-four local block in the minimal fifth-power module

The logarithmic solution belongs to an actual differential field.
Translation fixes the parameter and has nonzero third and zero fourth
variation. This is a formal local statement.
-/
namespace BinomialPowerSums.FifthFrobenius
open PowerSeries PrimeJet CompanionJets PeriodSubquotient
open DifferentialBound RelativePeriodAlgebra PrincipalAnnihilator FormalLogCube
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
local notation "QK" => RatFunc ℚ
local notation "L" => QuarticJet.L
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : Differential QuarticJet.Frobenius.LogField := ⟨QuarticJet.Frobenius.logDerivative⟩
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra

local instance : DifferentialAlgebra QK QuarticJet.Frobenius.LogField where
  deriv_algebraMap a := by
    change QuarticJet.Frobenius.logDerivative (QuarticJet.Frobenius.coefficient (QuarticJet.Frobenius.baseMap a)) =
      QuarticJet.Frobenius.coefficient (QuarticJet.Frobenius.baseMap (rationalParameter.deriv a))
    rw [QuarticJet.Frobenius.logDerivative,FormalLog.derivative_coefficient]
    exact congrArg QuarticJet.Frobenius.coefficient (QuarticJet.Frobenius.baseMap_derivative a)

def embedQ : ℚ⟦X⟧ →+* QuarticJet.Frobenius.LogField := QuarticJet.Frobenius.embed.comp (PowerSeries.map (Rat.castHom ℂ))

@[simp] theorem monodromy_embedQ (s : ℚ⟦X⟧) :
    QuarticJet.Frobenius.monodromy (embedQ s) = embedQ s :=
  QuarticJet.Frobenius.monodromy_coefficient _

theorem embedQ_injective : Function.Injective embedQ :=
  QuarticJet.Frobenius.coefficient.injective.comp (emb_injective.comp
    (PowerSeries.map_injective (Rat.castHom ℂ) (Rat.castHom ℂ).injective))

theorem embedQ_euler (s : ℚ⟦X⟧) : QuarticJet.Frobenius.logEuler (embedQ s) = embedQ (euler s) := by
  rw [embedQ,RingHom.comp_apply,QuarticJet.Frobenius.logEuler_embed]
  change QuarticJet.Frobenius.embed (QuarticJet.Frobenius.theta (PowerSeries.map (Rat.castHom ℂ) s)) =
    QuarticJet.Frobenius.embed (PowerSeries.map (Rat.castHom ℂ) (euler s))
  congr 1
  ext n
  simp [QuarticJet.Frobenius.coeff_theta,coeff_euler,coeff_map]

def realize (p : Quad ℚ) : QuarticJet.Frobenius.LogField :=
  embedQ (p 0) + embedQ (p 1)*QuarticJet.Frobenius.logarithm + embedQ (p 2)*QuarticJet.Frobenius.logarithm^2 +
    embedQ (p 3)*QuarticJet.Frobenius.logarithm^3

theorem realize_zero : realize (0 : Quad ℚ) = 0 := by simp [realize]
theorem realize_sub (p q : Quad ℚ) : realize (p-q) = realize p-realize q := by
  simp only [realize,Pi.sub_apply,map_sub]
  ring

theorem realize_nat_smul (k : ℕ) (p : Quad ℚ) :
    realize ((k : ℚ) • p) = (k : QuarticJet.Frobenius.LogField)*realize p := by
  simp only [realize,Pi.smul_apply,PowerSeries.smul_eq_C_mul,map_mul,map_natCast]
  ring

theorem realize_theta (p : Quad ℚ) : realize (theta p) = QuarticJet.Frobenius.logEuler (realize p) := by
  simp only [realize,theta,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,map_add,PowerSeries.smul_eq_C_mul,
    map_mul,map_ofNat,Derivation.leibniz,Derivation.leibniz_pow,
    QuarticJet.Frobenius.logEuler_logarithm,embedQ_euler,smul_eq_mul,mul_one]
  norm_num
  simp only [map_ofNat]
  ring

noncomputable def fallingLog : ℕ → QuarticJet.Frobenius.LogField → QuarticJet.Frobenius.LogField
  | 0, y => y
  | k+1, y => QuarticJet.Frobenius.logEuler (fallingLog k y) - k*fallingLog k y

theorem realize_fallingTheta (k : ℕ) (p : Quad ℚ) :
    realize (fallingTheta k p) = fallingLog k (realize p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fallingTheta,realize_sub,realize_theta,realize_nat_smul,ih,fallingLog]

theorem realize_operator {d : ℕ} (P : Fin (d+1) → ℚ[X]) (p : Quad ℚ) :
    realize (operator P p) =
      ∑ i, embedQ (P i : ℚ⟦X⟧)*fallingLog i.val (realize p) := by
  simp_rw [← realize_fallingTheta]
  simp only [realize,operator,map_sum,map_mul,Finset.sum_mul]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fallingLog_derivative (k : ℕ) (y : QuarticJet.Frobenius.LogField) :
    fallingLog k y = QuarticJet.Frobenius.coefficient QuarticJet.x^k*(QuarticJet.Frobenius.logDerivative^[k]) y := by
  induction k with
  | zero => simp [fallingLog]
  | succ k ih =>
    rw [fallingLog,ih,QuarticJet.Frobenius.logEuler,Derivation.smul_apply,smul_eq_mul,
      Derivation.leibniz,Derivation.leibniz_pow,QuarticJet.Frobenius.logDerivative_x]
    simp only [smul_eq_mul,nsmul_eq_mul,mul_one,Function.iterate_succ_apply']
    cases k with
    | zero => simp
    | succ k => simp [pow_succ,Nat.cast_add,Nat.cast_one]; ring

def rationalOperator : Fin 5 → QK :=
  fun i => algebraMap ℚ[X] QK (FifthLocal.ordinaryPolynomials i)

theorem rationalOperator_action (p : Quad ℚ) :
    (∑ i : Fin 5, algebraMap QK QuarticJet.Frobenius.LogField (rationalOperator i)*
      (QuarticJet.Frobenius.logDerivative^[i.val]) (realize p)) =
      realize (operator FifthLocal.seedFallingCoefficients p) := by
  rw [realize_operator]
  apply Finset.sum_congr rfl
  intro i _
  rw [fallingLog_derivative]
  have hc : algebraMap QK QuarticJet.Frobenius.LogField (rationalOperator i) =
      embedQ (FifthLocal.ordinaryPolynomials (K := ℚ) i : ℚ⟦X⟧) := by
    change QuarticJet.Frobenius.coefficient (QuarticJet.Frobenius.baseMap
      (algebraMap ℚ[X] QK (FifthLocal.ordinaryPolynomials (K := ℚ) i))) = _
    rw [QuarticJet.Frobenius.baseMap_polynomial,Polynomial.polynomial_map_coe]
    rfl
  rw [hc,← mul_assoc]
  congr 1
  have hx : QuarticJet.Frobenius.coefficient QuarticJet.x = embedQ (X : ℚ⟦X⟧) := by
    simp [embedQ,QuarticJet.Frobenius.embed,QuarticJet.x]
  rw [hx,← map_pow,← map_mul]
  have hp := congrArg (fun P : ℚ[X] => embedQ (P : ℚ⟦X⟧))
    (FifthLocal.seed_falling_to_ordinary i)
  simpa only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X] using hp.symm

def logarithmicSolution : QuarticJet.Frobenius.LogField := realize solution

theorem logarithmicSolution_equation :
    (∑ i : Fin 5, algebraMap QK QuarticJet.Frobenius.LogField (rationalOperator i)*
      (QuarticJet.Frobenius.logDerivative^[i.val]) logarithmicSolution) = 0 := by
  rw [logarithmicSolution,rationalOperator_action,solution_equation,realize_zero]

theorem third_variation : (variation QuarticJet.Frobenius.monodromy)^[3] logarithmicSolution =
    6*embedQ (solution 3) := by
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,variation,
    logarithmicSolution,realize,map_sub,map_add,map_mul,map_pow,map_one,
    monodromy_embedQ,QuarticJet.Frobenius.monodromy_logarithm]
  ring

theorem fourth_variation : (variation QuarticJet.Frobenius.monodromy)^[4] logarithmicSolution = 0 := by
  rw [Function.iterate_succ_apply',third_variation]
  simp only [variation,map_mul,map_ofNat,monodromy_embedQ,sub_self]

theorem third_variation_ne_zero : (variation QuarticJet.Frobenius.monodromy)^[3] logarithmicSolution ≠ 0 := by
  rw [third_variation]
  exact mul_ne_zero (by norm_num) ((map_ne_zero_iff embedQ embedQ_injective).mpr leading_ne_zero)

/-- The actual fifth-power scalar differential module has a formal local
unipotent block of length four. -/
theorem fifth_long_block :
    (scalarOperatorConnection (differentialCoefficients rationalOperator)).HasLongBlock QuarticJet.Frobenius.monodromy 3 := by
  have hy : Finsupp.linearCombination QK
      (fun n => (Differential.deriv^[n]) logarithmicSolution)
      (differentialCoefficients rationalOperator) = 0 := by
    change Finsupp.linearCombination QK
      (fun n => (QuarticJet.Frobenius.logDerivative^[n]) logarithmicSolution)
      (differentialCoefficients rationalOperator) = 0
    simpa [differentialCoefficients,Algebra.smul_def] using logarithmicSolution_equation
  obtain ⟨f,hf,he⟩ := solution_on_scalarOperatorConnection hy
  refine ⟨f,hf,Submodule.Quotient.mk (Finsupp.single 0 (1 : QK)),?_,?_⟩
  · simpa only [he] using fourth_variation
  · simpa only [he] using third_variation_ne_zero

theorem ramified_top_ne_zero (m : ℕ) (hm : 0 < m) :
    (variation (QuarticJet.Frobenius.monodromy^m))^[3] logarithmicSolution ≠ 0 :=
  variation_power_top_ne_zero fourth_variation third_variation_ne_zero hm

theorem rationalOperator_annihilates :
    RationalOperatorAnnihilates rationalOperator FifthLocal.fifthSeries := by
  apply (rationalOperatorAnnihilates_iff_of_clear rationalOperator 1
    (FifthLocal.ordinaryPolynomials (K := ℚ)) one_ne_zero
    (fun _ => by simp [rationalOperator]) _).mpr
  exact FifthLocal.fifth_seed_ordinary_equation

theorem rationalOperator_leading_ne_zero : rationalOperator (Fin.last 4) ≠ 0 := by
  intro hz
  have hP : FifthLocal.ordinaryPolynomials (K := ℚ) (Fin.last 4) = 0 :=
    (RatFunc.algebraMap_injective ℚ) (hz.trans (map_zero _).symm)
  change FifthLocal.ordinaryPolynomials (K := ℚ) (4 : Fin 5) = 0 at hP
  change (Polynomial.X^4*(4*Polynomial.X-7)^2*(32*Polynomial.X-1)*
    (Polynomial.X^2-11*Polynomial.X-1) : ℚ[X]) = 0 at hP
  have hh := congrArg (Polynomial.eval (1 : ℚ)) hP
  norm_num at hh

/-- Exact order and rank four, the certified annihilator, and its actual
formal block of length four are attached to the same fifth-power seed. -/
theorem fifth_minimal_with_long_block :
    IsLeast {n | HasRationalOrderAtMost n FifthLocal.fifthSeries} 4 ∧
    RationalOperatorAnnihilates rationalOperator FifthLocal.fifthSeries ∧
    rationalOperator (Fin.last 4) ≠ 0 ∧
    Module.finrank QK ((ℕ →₀ QK) ⧸
      (differentialRightProduct (differentialCoefficients rationalOperator)).range) = 4 ∧
    (scalarOperatorConnection (differentialCoefficients rationalOperator)).HasLongBlock
      QuarticJet.Frobenius.monodromy 3 := by
  have hl : IsLeast {n | HasRationalOrderAtMost n FifthLocal.fifthSeries} 4 :=
    FifthSeedOrder.least_rational
  exact ⟨hl,rationalOperator_annihilates,rationalOperator_leading_ne_zero,
    finrank_minimalOperatorQuotient hl rationalOperator_annihilates
      rationalOperator_leading_ne_zero,fifth_long_block⟩

end
end BinomialPowerSums.FifthFrobenius
