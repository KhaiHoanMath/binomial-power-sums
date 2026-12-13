import BinomialPowerSums.FifthSimple
import BinomialPowerSums.HigherConnectionExtension

/-!
# The complex parameter field in the fifth-power logarithm field

These scalar structures extend ℚ(z) to ℂ(z), with the ordinary parameter
derivative. The formal logarithm translation fixes the enlarged base.
-/

namespace BinomialPowerSums.FifthComplex

open RelativePeriodAlgebra DifferentialEquation CompanionJets PrimeJet PrincipalAnnihilator
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false

abbrev QK := RatFunc ℚ
abbrev K := RatFunc ℂ
abbrev L := LaurentSeries ℂ
abbrev E := QuarticJet.Frobenius.LogField

@[instance_reducible] def rationalAlgebra : Algebra QK K := ofRational.toAlgebra

private theorem polynomial_formallyEtale : Algebra.FormallyEtale (Polynomial ℂ) K :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial ℂ))

/-- The ordinary derivative on ℂ(z). -/
@[instance_reducible] def parameter : Differential K := by
  letI := polynomial_formallyEtale
  exact ⟨(liftEtale K (Polynomial.derivative' (R := ℂ))).restrictScalars ℤ⟩

@[simp] theorem parameter_polynomial (p : Polynomial ℂ) :
    parameter.deriv (algebraMap (Polynomial ℂ) K p) =
      algebraMap (Polynomial ℂ) K p.derivative := by
  let := polynomial_formallyEtale
  exact liftEtale_algebraMap K Polynomial.derivative' p

attribute [local instance] rationalAlgebra parameter

theorem parameter_rational (a : QK) :
    parameter.deriv (ofRational a) = ofRational (rationalParameter.deriv a) := by
  have hp (p : Polynomial ℚ) :
      parameter.deriv (ofRational (algebraMap (Polynomial ℚ) QK p)) =
        ofRational (rationalParameter.deriv (algebraMap (Polynomial ℚ) QK p)) := by
    rw [ofRational_poly,parameter_polynomial,rationalParameter_algebraMap,
      ofRational_poly,Polynomial.derivative_map]
  induction a using RatFunc.induction_on with
  | f p q _ =>
    simp only [map_div₀,Derivation.leibniz_div,smul_eq_mul,hp,map_mul,map_sub,map_pow,map_inv₀]

theorem rationalDifferentialAlgebra : DifferentialAlgebra QK K where
  deriv_algebraMap := parameter_rational

theorem parameter_laurent (a : K) :
    laurentD (algebraMap K L a) = algebraMap K L (parameter.deriv a) := by
  have hp (p : Polynomial ℂ) :
      laurentD (algebraMap K L (algebraMap (Polynomial ℂ) K p)) =
        algebraMap K L (parameter.deriv (algebraMap (Polynomial ℂ) K p)) := by
    rw [parameter_polynomial]
    change laurentD ((p : K) : L) = ((p.derivative : K) : L)
    rw [← RatFunc.coe_coe,← RatFunc.coe_coe]
    exact deriv_emb (p : PowerSeries ℂ) |>.trans (by rw [PowerSeries.derivative_coe]; rfl)
  induction a using RatFunc.induction_on with
  | f p q _ =>
    simp only [map_div₀,Derivation.leibniz_div,smul_eq_mul,hp,map_mul,map_sub,map_pow,map_inv₀]

@[instance_reducible] def logarithmAlgebra : Algebra K E :=
  (QuarticJet.Frobenius.coefficient.comp (algebraMap K L)).toAlgebra

attribute [local instance] logarithmAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra

theorem rationalLaurentTower : IsScalarTower QK K L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] rationalLaurentTower

theorem rationalLogarithmTower :
    @IsScalarTower QK K E rationalAlgebra.toSMul logarithmAlgebra.toSMul
      QuarticJet.Frobenius.logBaseAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem laurentLogarithmTower :
    @IsScalarTower K L E (RatFunc.liftAlgebra ℂ L).toSMul
      (inferInstance : Algebra L E).toSMul logarithmAlgebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

local instance : Differential L := ⟨laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem logarithmDifferentialAlgebra : DifferentialAlgebra K E where
  deriv_algebraMap a := by
    change QuarticJet.Frobenius.logDerivative
      (QuarticJet.Frobenius.coefficient (algebraMap K L a)) =
        QuarticJet.Frobenius.coefficient (algebraMap K L (parameter.deriv a))
    rw [QuarticJet.Frobenius.logDerivative,FormalLog.derivative_coefficient]
    exact congrArg QuarticJet.Frobenius.coefficient (parameter_laurent a)

/-- The existing formal translation now fixes ℂ(z), not only ℚ(z). -/
def turn : E ≃ₐ[K] E :=
  { (FormalLog.turn L).toRingEquiv with
    commutes' := fun a => FormalLog.turn_coefficient L (algebraMap K L a) }

theorem turn_apply (x : E) : turn x = QuarticJet.Frobenius.monodromy x := rfl

theorem turn_derivative (x : E) :
    QuarticJet.Frobenius.logDerivative (turn x) =
      turn (QuarticJet.Frobenius.logDerivative x) :=
  QuarticJet.Frobenius.monodromy_differential x

end
end BinomialPowerSums.FifthComplex
