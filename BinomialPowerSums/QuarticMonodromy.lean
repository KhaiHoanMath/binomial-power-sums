import BinomialPowerSums.QuarticFrobenius
import BinomialPowerSums.QuarticJetOrder
import BinomialPowerSums.MiddleConstituent

/-! # An actual length-three formal local block for the quartic seed

The differential field is the rational function field in a formal
logarithm over the complex Laurent field. Its derivative extends the
ordinary derivative in the original parameter, and its formal turn
fixes that parameter and adds one to the logarithm. The explicit quartic
operator has least order three. Its scalar module has a solution with a
nonzero second variation and zero third variation.
-/

namespace BinomialPowerSums.QuarticJet.Frobenius
open PowerSeries PrimeJet CompanionJets PeriodSubquotient
open DifferentialBound RelativePeriodAlgebra PrincipalAnnihilator
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option maxRecDepth 6000
local notation "QK" => RatFunc ℚ

local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : Differential LogField := ⟨logDerivative⟩

def baseMap : QK →+* L := (algebraMap K L).comp ofRational

@[instance_reducible] def baseAlgebra : Algebra QK L := baseMap.toAlgebra
@[instance_reducible] def logBaseAlgebra : Algebra QK LogField :=
  (coefficient.comp baseMap).toAlgebra
attribute [local instance] baseAlgebra logBaseAlgebra

theorem baseMap_polynomial (P : ℚ[X]) :
    baseMap (algebraMap ℚ[X] QK P) = emb (P.map (Rat.castHom ℂ) : ℂ⟦X⟧) := by
  rw [baseMap,RingHom.comp_apply,ofRational_poly]
  exact (RatFunc.coe_coe _).symm

theorem baseMap_derivative (a : QK) :
    laurentD (baseMap a) = baseMap (rationalParameter.deriv a) := by
  have hp (P : ℚ[X]) : laurentD (baseMap (algebraMap ℚ[X] QK P)) =
      baseMap (rationalParameter.deriv (algebraMap ℚ[X] QK P)) := by
    rw [baseMap_polynomial,deriv_emb,rationalParameter_algebraMap,baseMap_polynomial]
    congr 1
    rw [PowerSeries.derivative_coe,Polynomial.derivative_map]
  induction a using RatFunc.induction_on with
  | f P Q _ =>
    simp only [map_div₀,Derivation.leibniz_div,smul_eq_mul,hp,map_mul,map_sub,map_pow,map_inv₀]

local instance : DifferentialAlgebra QK LogField where
  deriv_algebraMap a := by
    change logDerivative (coefficient (baseMap a)) =
      coefficient (baseMap (rationalParameter.deriv a))
    rw [logDerivative,FormalLog.derivative_coefficient]
    exact congrArg coefficient (baseMap_derivative a)

/-- The formal turn is an automorphism over the original parameter field. -/
def monodromy : LogField ≃ₐ[QK] LogField :=
  { (FormalLog.turn L).toRingEquiv with
    commutes' := fun a => FormalLog.turn_coefficient L (baseMap a) }

@[simp] theorem monodromy_coefficient (a : L) : monodromy (coefficient a) = coefficient a :=
  FormalLog.turn_coefficient L a

@[simp] theorem monodromy_logarithm : monodromy logarithm = logarithm + 1 :=
  FormalLog.turn_log L

theorem monodromy_differential (a : LogField) :
    logDerivative (monodromy a) = monodromy (logDerivative a) :=
  FormalLog.derivative_turn L x⁻¹ a

theorem second_variation : (variation monodromy)^[2] logarithmicSolution = 2 * embed f₀ := by
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,variation,
    logarithmicSolution,embed,RingHom.comp_apply,map_sub,map_add,map_mul,map_pow,
    map_one,monodromy_coefficient,monodromy_logarithm]
  ring

theorem third_variation : (variation monodromy)^[3] logarithmicSolution = 0 := by
  rw [Function.iterate_succ_apply',second_variation]
  change monodromy (2*coefficient (emb f₀)) - 2*coefficient (emb f₀) = 0
  rw [map_mul,map_ofNat,monodromy_coefficient,sub_self]

theorem second_variation_ne_zero : (variation monodromy)^[2] logarithmicSolution ≠ 0 := by
  rw [second_variation]
  exact mul_ne_zero (by norm_num) leading_logarithmic_coefficient_ne_zero

/-- The ordinary quartic operator in ordinary derivatives, over ℚ[z]. -/
def polynomialOperator : Fin 4 → ℚ[X] :=
  ![-(2*Polynomial.X+60*Polynomial.X^2),
    Polynomial.X*(1-40*Polynomial.X-444*Polynomial.X^2),
    3*Polynomial.X^2*(1-18*Polynomial.X-128*Polynomial.X^2),
    Polynomial.X^3*(1-12*Polynomial.X-64*Polynomial.X^2)]

def rationalOperator : Fin 4 → QK := fun i => algebraMap ℚ[X] QK (polynomialOperator i)

@[simp] private theorem vector_first {A : Type*} (a b c d : A) :
    (![a,b,c,d] : Fin 4 → A) 0 = a := rfl
@[simp] private theorem vector_second {A : Type*} (a b c d : A) :
    (![a,b,c,d] : Fin 4 → A) 1 = b := rfl
@[simp] private theorem vector_third {A : Type*} (a b c d : A) :
    (![a,b,c,d] : Fin 4 → A) 2 = c := rfl
@[simp] private theorem vector_fourth {A : Type*} (a b c d : A) :
    (![a,b,c,d] : Fin 4 → A) 3 = d := rfl

@[simp] private theorem coe_numeral (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : ℂ[X]) : ℂ⟦X⟧) = (ofNat(n) : ℂ⟦X⟧) :=
  map_ofNat Polynomial.coeToPowerSeries.ringHom n

private theorem equation_derivatives (s : ℂ⟦X⟧) :
    equation s = -(2*X+60*X^2)*s + X*(1-40*X-444*X^2)*derivative ℂ s +
      3*X^2*(1-18*X-128*X^2)*derivative ℂ (derivative ℂ s) +
      X^3*(1-12*X-64*X^2)*derivative ℂ (derivative ℂ (derivative ℂ s)) := by
  simp only [equation,theta,Derivation.leibniz,map_add,derivative_X,smul_eq_mul,
    mul_one,map_ofNat]
  ring

private theorem complex_derivatives (s : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.map (Rat.castHom ℂ) ((derivative ℚ)^[n] s) =
      (derivative ℂ)^[n] (PowerSeries.map (Rat.castHom ℂ) s) := by
  ext k
  simp only [coeff_map,coeff_iterate_derivative,map_mul,map_natCast]

theorem rationalOperator_annihilates :
    RationalOperatorAnnihilates rationalOperator (PowerSeries.mk QuarticJet.primary) := by
  apply (rationalOperatorAnnihilates_iff_of_clear rationalOperator 1 polynomialOperator
    one_ne_zero (fun _ => by simp [rationalOperator]) _).mpr
  apply PowerSeries.map_injective (Rat.castHom ℂ) (Rat.castHom ℂ).injective
  have hf : PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk QuarticJet.primary) = f₀ := by
    ext n
    simp [QuarticJet.primary,f₀]
  have he := seed_equation
  rw [equation_derivatives] at he
  rw [Fin.sum_univ_four]
  simp only [map_add,map_mul,map_zero]
  simp only [complex_derivatives,hf,← Polynomial.polynomial_map_coe]
  simpa only [polynomialOperator,
    vector_first,vector_second,vector_third,vector_fourth,
    Fin.val_zero,Fin.val_one,show (2 : Fin 4).val = 2 from rfl,
    show (3 : Fin 4).val = 3 from rfl,
    Function.iterate_succ_apply',Function.iterate_zero_apply,
    Polynomial.map_neg,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_ofNat,Polynomial.map_one,Polynomial.map_X,
    Polynomial.coe_neg,Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_mul,
    Polynomial.coe_pow,coe_numeral,Polynomial.coe_one,Polynomial.coe_X] using he

theorem logDerivative_x : logDerivative (coefficient x) = 1 := by
  rw [logDerivative,FormalLog.derivative_coefficient]
  change coefficient (laurentD x) = 1
  rw [x,deriv_emb,derivative_X,map_one,map_one]

theorem rationalOperator_action (y : LogField) :
    ∑ i : Fin 4, algebraMap QK LogField (rationalOperator i) *
      (logDerivative^[i.val]) y = logEquation y := by
  have hc (i : Fin 4) : algebraMap QK LogField (rationalOperator i) =
      embed (polynomialOperator i |>.map (Rat.castHom ℂ) : ℂ⟦X⟧) := by
    exact congrArg coefficient (baseMap_polynomial (polynomialOperator i))
  simp only [hc,Fin.sum_univ_four,polynomialOperator,vector_first,vector_second,
    vector_third,vector_fourth,Fin.val_zero,Fin.val_one,
    show (2 : Fin 4).val = 2 from rfl,show (3 : Fin 4).val = 3 from rfl,
    Function.iterate_succ_apply',Function.iterate_zero_apply,
    Polynomial.map_neg,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_ofNat,Polynomial.map_one,Polynomial.map_X,
    Polynomial.coe_neg,Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_mul,
    Polynomial.coe_pow,coe_numeral,Polynomial.coe_one,Polynomial.coe_X,
    map_neg,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one]
  simp only [show embed X = coefficient x from rfl,logEquation,logEuler,
    Derivation.smul_apply,smul_eq_mul,Derivation.leibniz,map_add,logDerivative_x,
    mul_one]
  ring

theorem rationalOperator_leading_ne_zero : rationalOperator (Fin.last 3) ≠ 0 := by
  intro hz
  have hP : polynomialOperator (Fin.last 3) = 0 :=
    (RatFunc.algebraMap_injective ℚ) (hz.trans (map_zero _).symm)
  change polynomialOperator (3 : Fin 4) = 0 at hP
  have he := congrArg (Polynomial.eval (1 : ℚ)) hP
  norm_num [polynomialOperator] at he

/-- The minimal scalar differential module of the ordinary quartic has
an actual formal local block of length three. -/
theorem quartic_long_block :
    (scalarOperatorConnection (differentialCoefficients rationalOperator)).HasLongBlock monodromy 2 := by
  have hy : Finsupp.linearCombination QK
      (fun n => (Differential.deriv^[n]) logarithmicSolution)
      (differentialCoefficients rationalOperator) = 0 := by
    change Finsupp.linearCombination QK (fun n => (logDerivative^[n]) logarithmicSolution)
      (differentialCoefficients rationalOperator) = 0
    simpa [differentialCoefficients,Algebra.smul_def] using
      (rationalOperator_action logarithmicSolution).trans logarithmicSolution_equation
  obtain ⟨f,hf,he⟩ := solution_on_scalarOperatorConnection hy
  refine ⟨f,hf,Submodule.Quotient.mk (Finsupp.single 0 (1 : QK)),?_,?_⟩
  · simpa only [he] using third_variation
  · simpa only [he] using second_variation_ne_zero

/-- The same length-three obstruction survives every positive ramification. -/
theorem ramified_top_ne_zero (m : ℕ) (hm : 0 < m) :
    (variation (monodromy^m))^[2] logarithmicSolution ≠ 0 :=
  variation_power_top_ne_zero third_variation second_variation_ne_zero hm

/-- Exact order, rank, a concrete rational annihilator, and its formal
length-three local block, with no analytic or geometric hypotheses. -/
theorem quartic_minimal_with_long_block :
    IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk QuarticJet.primary)} 3 ∧
    RationalOperatorAnnihilates rationalOperator (PowerSeries.mk QuarticJet.primary) ∧
    rationalOperator (Fin.last 3) ≠ 0 ∧
    Module.finrank QK ((ℕ →₀ QK) ⧸
      (differentialRightProduct (differentialCoefficients rationalOperator)).range) = 3 ∧
    (scalarOperatorConnection (differentialCoefficients rationalOperator)).HasLongBlock monodromy 2 :=
  ⟨QuarticJet.least_rational,rationalOperator_annihilates,rationalOperator_leading_ne_zero,
    finrank_minimalOperatorQuotient QuarticJet.least_rational rationalOperator_annihilates
      rationalOperator_leading_ne_zero,quartic_long_block⟩

end
end BinomialPowerSums.QuarticJet.Frobenius
