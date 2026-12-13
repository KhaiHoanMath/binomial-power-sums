import BinomialPowerSums.FifthSolutionNormality
import BinomialPowerSums.FifthConifoldFullSolutions
import BinomialPowerSums.DifferentialFundamentalMatrix

/-!
# The full conifold system over the complex parameter field

The affine parameter embedding sends `z` to `(x+1)/32`. It extends
the existing rational conifold embedding and is compatible with the
original derivative `32 d/dx`. Thus the complete conifold system is a
fundamental system for precisely the same module over `ℂ(z)` as the
origin system.
-/

namespace BinomialPowerSums.FifthConifoldComplex

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FifthComplex
open FifthLocal
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩
local instance : Invertible (1/32 : ℂ) := invertibleOfNonzero (by norm_num)

def affinePolynomial : Polynomial ℂ ≃ₐ[ℂ] Polynomial ℂ :=
  Polynomial.algEquivCMulXAddC (1/32) (1/32)

def affineRational : K ≃ₐ[ℂ] K := IsFractionRing.algEquivOfAlgEquiv affinePolynomial

theorem affine_polynomial_derivative (p : Polynomial ℂ) :
    (32 : Polynomial ℂ)*(affinePolynomial p).derivative = affinePolynomial p.derivative := by
  have hc : (32 : Polynomial ℂ)*Polynomial.C (1/32) = 1 := by
    calc
      (32 : Polynomial ℂ)*Polynomial.C (1/32) = Polynomial.C (32 : ℂ)*Polynomial.C (1/32) := by
        rw [map_ofNat]
      _ = Polynomial.C ((32 : ℂ)*(1/32)) := (map_mul _ _ _).symm
      _ = 1 := by norm_num
  simp only [affinePolynomial,Polynomial.algEquivCMulXAddC_apply,← Polynomial.comp_eq_aeval,
    Polynomial.derivative_comp,Polynomial.derivative_mul,Polynomial.derivative_add,
    Polynomial.derivative_C,Polynomial.derivative_X,zero_mul,zero_add,mul_one,add_zero]
  rw [← mul_assoc,hc,one_mul]

theorem affine_derivative (a : K) :
    32*parameter.deriv (affineRational a) = affineRational (parameter.deriv a) := by
  let D : Derivation ℤ K K := (32 : K) • parameter.deriv
  have hp (p : Polynomial ℂ) : D (affineRational (algebraMap (Polynomial ℂ) K p)) =
      affineRational (parameter.deriv (algebraMap (Polynomial ℂ) K p)) := by
    simp only [D,Derivation.smul_apply,smul_eq_mul,affineRational,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap,parameter_polynomial]
    have h := congrArg (algebraMap (Polynomial ℂ) K) (affine_polynomial_derivative p)
    simpa only [map_mul,map_ofNat] using h
  change D (affineRational a) = _
  induction a using RatFunc.induction_on with
  | f p q _ =>
    simp only [map_div₀,Derivation.leibniz_div,smul_eq_mul,hp,map_mul,map_sub,map_pow,map_inv₀]

theorem affine_polynomial_rational (p : Polynomial ℚ) :
    affinePolynomial (p.map (Rat.castHom ℂ)) =
      (ConifoldModule.affinePolynomial p).map (Rat.castHom ℂ) := by
  simp only [affinePolynomial,ConifoldModule.affinePolynomial,
    Polynomial.algEquivCMulXAddC_apply,← Polynomial.comp_eq_aeval,
    Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
  congr 2 <;> norm_num

theorem affine_rational (a : QK) :
    affineRational (PrincipalAnnihilator.ofRational a) =
      PrincipalAnnihilator.ofRational (ConifoldModule.affineRational a) := by
  have hp (p : Polynomial ℚ) :
      affineRational (PrincipalAnnihilator.ofRational (algebraMap (Polynomial ℚ) QK p)) =
        PrincipalAnnihilator.ofRational
          (ConifoldModule.affineRational (algebraMap (Polynomial ℚ) QK p)) := by
    rw [PrincipalAnnihilator.ofRational_poly,affineRational,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap,ConifoldModule.affineRational,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap,PrincipalAnnihilator.ofRational_poly,
      affine_polynomial_rational]
  induction a using RatFunc.induction_on with
  | f p q _ => simp only [map_div₀,hp]

def baseMap : K →+* ConifoldField.Laurent :=
  (algebraMap K L).comp affineRational.toRingHom

@[instance_reducible] def complexAlgebra : Algebra K ConifoldField.Field :=
  (ConifoldField.coefficient.comp baseMap).toAlgebra

attribute [local instance] complexAlgebra

theorem rationalTower :
    @IsScalarTower QK K ConifoldField.Field rationalAlgebra.toSMul complexAlgebra.toSMul
      ConifoldModule.logBaseAlgebra.toSMul := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  change ConifoldField.coefficient (ConifoldModule.baseMap a) =
    ConifoldField.coefficient ((algebraMap K L) (affineRational (PrincipalAnnihilator.ofRational a)))
  rw [affine_rational]
  rfl

attribute [local instance] rationalTower

theorem complexDifferentialAlgebra : DifferentialAlgebra K ConifoldField.Field where
  deriv_algebraMap a := by
    change ConifoldField.originalDerivative (ConifoldField.coefficient (baseMap a)) =
      ConifoldField.coefficient (baseMap (parameter.deriv a))
    rw [ConifoldField.originalDerivative,Derivation.smul_apply,smul_eq_mul,
      ConifoldField.localDerivative,FormalLog.derivative_coefficient]
    change (32 : ConifoldField.Field)*ConifoldField.coefficient
      (CompanionJets.laurentD ((algebraMap K L) (affineRational a))) = _
    rw [parameter_laurent,← map_ofNat ConifoldField.coefficient 32,← map_mul]
    congr 1
    rw [← map_ofNat (algebraMap K L) 32,← map_mul,affine_derivative]
    rfl

attribute [local instance] complexDifferentialAlgebra

theorem constantTower :
    @IsScalarTower ℂ K ConifoldField.Field (inferInstance : Algebra ℂ K).toSMul
      complexAlgebra.toSMul (inferInstance : Algebra ℂ ConifoldField.Field).toSMul := by
  apply IsScalarTower.of_algebraMap_eq
  intro c
  change algebraMap ℂ ConifoldField.Field c = ConifoldField.coefficient
    ((algebraMap K L) (affineRational (algebraMap ℂ K c)))
  rw [affineRational.commutes c]
  exact FifthSolutionField.complex_constant_tower c

/-- The actual conifold functionals extended to the complex base. -/
def functional (i : Fin 4) : FifthComplex.Module →ₗ[K] ConifoldField.Field :=
  Connection.extendFunctional rationalBasis (ConifoldModule.basisFunctionals i)

theorem functional_solution (i : Fin 4) : connection.IsSolution (functional i) :=
  Connection.extend_solution FifthFrobenius.Full.connection rationalBasis
    (ConifoldModule.basisFunctionals_solution i)

theorem functional_independent : LinearIndependent ConifoldField.Field functional :=
  Connection.independent_extended rationalBasis ConifoldModule.basisFunctionals
    ConifoldModule.basisFunctionals_independent

def fundamentalMatrix : Matrix (Fin 4) (Fin 4) ConifoldField.Field :=
  fun i j => functional j (Pi.single i 1)

private def evaluateBasis :
    (FifthComplex.Module →ₗ[K] ConifoldField.Field) →ₗ[ConifoldField.Field]
      (Fin 4 → ConifoldField.Field) where
  toFun f i := f (Pi.single i 1)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private theorem evaluateBasis_injective : Function.Injective evaluateBasis := by
  intro f g h
  apply LinearMap.ext
  intro v
  rw [← Finset.univ_sum_single v,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Pi.single i (v i) = (v i) • Pi.single i (1 : K) by
    rw [← Pi.single_smul']; simp only [smul_eq_mul,mul_one]]
  rw [f.map_smul,g.map_smul]
  change algebraMap K ConifoldField.Field (v i) * f (Pi.single i 1) =
    algebraMap K ConifoldField.Field (v i) * g (Pi.single i 1)
  exact congrArg (fun x : ConifoldField.Field => algebraMap K ConifoldField.Field (v i) * x)
    (congrFun h i)

theorem fundamentalMatrix_isUnit : IsUnit fundamentalMatrix := by
  apply Matrix.linearIndependent_cols_iff_isUnit.mp
  exact functional_independent.map' evaluateBasis
    (LinearMap.ker_eq_bot.mpr evaluateBasis_injective)

/-- The conifold Wronskian, with its certified inverse. -/
def fundamentalUnit : (Matrix (Fin 4) (Fin 4) ConifoldField.Field)ˣ :=
  fundamentalMatrix_isUnit.unit

@[simp] theorem fundamentalUnit_val :
    (fundamentalUnit : Matrix (Fin 4) (Fin 4) ConifoldField.Field) = fundamentalMatrix :=
  fundamentalMatrix_isUnit.unit_spec

theorem fundamentalMatrix_equation :
    DifferentialMatrix.derivative fundamentalMatrix =
      FifthSolutionField.systemMatrix.map (algebraMap K ConifoldField.Field)*fundamentalMatrix := by
  funext i j
  change (functional j (Pi.single i 1))′ = _
  rw [functional_solution j]
  have he (v : FifthComplex.Module) : functional j v =
      ∑ k, algebraMap K ConifoldField.Field (v k)*functional j (Pi.single k 1) := by
    conv_lhs => rw [← (Pi.basisFun K (Fin 4)).sum_repr v]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [(functional j).map_smul]
    simp only [Pi.basisFun_apply,Pi.basisFun_repr,Algebra.smul_def]
  exact he (connection.deriv (Pi.single i 1))

theorem constants (a : ConifoldField.Field) (ha : a′ = 0) :
    ∃ c : ℂ, a = algebraMap ℂ ConifoldField.Field c :=
  ConifoldModule.original_constants a ha

theorem constant_derivative (c : ℂ) : (algebraMap ℂ ConifoldField.Field c)′ = 0 := by
  change ConifoldField.originalDerivative (ConifoldField.embed (PowerSeries.C c)) = 0
  rw [ConifoldField.originalDerivative,Derivation.smul_apply,ConifoldField.localDerivative_embed,
    PowerSeries.derivative_C,map_zero,smul_zero]

end
end BinomialPowerSums.FifthConifoldComplex
