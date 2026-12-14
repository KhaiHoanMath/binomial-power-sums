import BinomialPowerSums.OrdinaryPointFundamental
import BinomialPowerSums.FifthConifoldComplex

/-!
# A complete log-free quartic system at the fifth-power conifold

At the fifth-power singular point `z = 1/32`, the ordinary quartic
operator is regular.  Its leading coefficient is `9/524288`, so the
ordinary-point construction produces an invertible quartic Wronskian
over `ℂ[[x]]`, with `z = (x+1)/32`.  Embedded in the existing fifth-power
conifold field, this entire quartic system is fixed by logarithm
translation.  All matrices refer to the original parameter derivation.
-/

namespace BinomialPowerSums.QuarticAtFifthConifold

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FifthComplex FifthLocal
open scoped Differential PowerSeries RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
set_option backward.isDefEq.respectTransparency false

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩

abbrev LocalField := ConifoldField.Field

local instance : CharZero LocalField :=
  charZero_of_injective_algebraMap (algebraMap ℂ LocalField).injective

def parameterSeries : ℂ⟦X⟧ := PowerSeries.C (1/32)*(PowerSeries.X+1)

def coefficients : Fin 4 → ℂ⟦X⟧ :=
  ![-(2*parameterSeries+60*parameterSeries^2),
    parameterSeries*(1-40*parameterSeries-444*parameterSeries^2),
    3*parameterSeries^2*(1-18*parameterSeries-128*parameterSeries^2),
    parameterSeries^3*(1-12*parameterSeries-64*parameterSeries^2)]

theorem leading_constant : PowerSeries.constantCoeff (coefficients 3) = 9/524288 := by
  norm_num [coefficients,parameterSeries,map_ofNat]

theorem leading_constant_ne_zero : PowerSeries.constantCoeff (coefficients 3) ≠ 0 := by
  rw [leading_constant]
  norm_num

theorem leading_inverse : coefficients 3*(coefficients 3)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ leading_constant_ne_zero

/-- The ordinary-derivative quartic companion system, expressed in `x`. -/
def localMatrix : Matrix (Fin 3) (Fin 3) ℂ⟦X⟧ :=
  ![![0,PowerSeries.C (1/32),0],
    ![0,0,PowerSeries.C (1/32)],
    ![-PowerSeries.C (1/32)*coefficients 0*(coefficients 3)⁻¹,
      -PowerSeries.C (1/32)*coefficients 1*(coefficients 3)⁻¹,
      -PowerSeries.C (1/32)*coefficients 2*(coefficients 3)⁻¹]]

def formalMatrix : Matrix (Fin 3) (Fin 3) ℂ⟦X⟧ := OrdinaryPoint.fundamental localMatrix

theorem formalMatrix_isUnit : IsUnit formalMatrix := OrdinaryPoint.fundamental_isUnit localMatrix

theorem formalMatrix_initial : formalMatrix.map PowerSeries.constantCoeff = 1 :=
  OrdinaryPoint.fundamental_initial localMatrix

theorem formalMatrix_equation :
    (fun i j => PowerSeries.derivative ℂ (formalMatrix i j)) = localMatrix*formalMatrix :=
  OrdinaryPoint.fundamental_equation localMatrix

theorem formalMatrix_derivative_zero (j : Fin 3) :
    PowerSeries.derivative ℂ (formalMatrix 0 j) = PowerSeries.C (1/32)*formalMatrix 1 j := by
  have h := congrFun (congrFun formalMatrix_equation 0) j
  simpa [localMatrix,Matrix.mul_apply,Fin.sum_univ_succ] using h

theorem formalMatrix_derivative_one (j : Fin 3) :
    PowerSeries.derivative ℂ (formalMatrix 1 j) = PowerSeries.C (1/32)*formalMatrix 2 j := by
  have h := congrFun (congrFun formalMatrix_equation 1) j
  simpa [localMatrix,Matrix.mul_apply,Fin.sum_univ_succ] using h

theorem formalMatrix_derivative_two (j : Fin 3) :
    PowerSeries.derivative ℂ (formalMatrix 2 j) =
      -PowerSeries.C (1/32)*(coefficients 3)⁻¹*
        (coefficients 0*formalMatrix 0 j+coefficients 1*formalMatrix 1 j+
          coefficients 2*formalMatrix 2 j) := by
  have h := congrFun (congrFun formalMatrix_equation 2) j
  simp [Matrix.mul_apply,Fin.sum_univ_succ,localMatrix] at h
  rw [h]
  ring

/-- The complete quartic Wronskian in the same field as the fifth conifold system. -/
def fundamentalMatrix : Matrix (Fin 3) (Fin 3) LocalField := formalMatrix.map ConifoldField.embed

theorem fundamentalMatrix_isUnit : IsUnit fundamentalMatrix :=
  formalMatrix_isUnit.map ConifoldField.embed.mapMatrix

def fundamentalUnit : (Matrix (Fin 3) (Fin 3) LocalField)ˣ := fundamentalMatrix_isUnit.unit

@[simp] theorem fundamentalUnit_val :
    (fundamentalUnit : Matrix (Fin 3) (Fin 3) LocalField) = fundamentalMatrix :=
  fundamentalMatrix_isUnit.unit_spec

/-- The fifth conifold loop acts trivially on the entire quartic system. -/
theorem turn_fundamentalMatrix (i j : Fin 3) :
    ConifoldField.turn (fundamentalMatrix i j) = fundamentalMatrix i j :=
  ConifoldField.turn_embed _

private theorem derivative_embed (f : ℂ⟦X⟧) :
    (ConifoldField.embed f)′ = 32*ConifoldField.embed (PowerSeries.derivative ℂ f) := by
  change ConifoldField.originalDerivative (ConifoldField.embed f) = _
  rw [ConifoldField.originalDerivative,Derivation.smul_apply,smul_eq_mul,
    ConifoldField.localDerivative_embed]

private theorem embed_C (c : ℂ) :
    ConifoldField.embed (PowerSeries.C c) = algebraMap ℂ LocalField c := by
  have he : PrimeJet.emb (PowerSeries.C c) = algebraMap ℂ ConifoldField.Laurent c := by
    rw [LaurentSeries.algebraMap_apply]
    exact PowerSeries.coe_C c
  change algebraMap ConifoldField.Laurent LocalField (PrimeJet.emb (PowerSeries.C c)) = _
  rw [he]
  exact (IsScalarTower.algebraMap_apply ℂ ConifoldField.Laurent LocalField c).symm

theorem derivative_zero (j : Fin 3) :
    (fundamentalMatrix 0 j)′ = fundamentalMatrix 1 j := by
  change (ConifoldField.embed (formalMatrix 0 j))′ = ConifoldField.embed (formalMatrix 1 j)
  rw [derivative_embed,formalMatrix_derivative_zero,map_mul,embed_C]
  simp only [map_div₀,map_one,map_ofNat]
  field_simp

theorem derivative_one (j : Fin 3) :
    (fundamentalMatrix 1 j)′ = fundamentalMatrix 2 j := by
  change (ConifoldField.embed (formalMatrix 1 j))′ = ConifoldField.embed (formalMatrix 2 j)
  rw [derivative_embed,formalMatrix_derivative_one,map_mul,embed_C]
  simp only [map_div₀,map_one,map_ofNat]
  field_simp

theorem derivative_two (j : Fin 3) :
    (fundamentalMatrix 2 j)′ = -ConifoldField.embed ((coefficients 3)⁻¹)*
      (ConifoldField.embed (coefficients 0)*fundamentalMatrix 0 j+
        ConifoldField.embed (coefficients 1)*fundamentalMatrix 1 j+
        ConifoldField.embed (coefficients 2)*fundamentalMatrix 2 j) := by
  change (ConifoldField.embed (formalMatrix 2 j))′ = _
  rw [derivative_embed,formalMatrix_derivative_two]
  simp only [map_mul,map_neg,map_add,embed_C,map_div₀,map_one,map_ofNat]
  dsimp only [fundamentalMatrix,Matrix.map_apply]
  field_simp <;> ring

theorem scalar_equation (j : Fin 3) :
    ConifoldField.embed (coefficients 0)*fundamentalMatrix 0 j+
    ConifoldField.embed (coefficients 1)*fundamentalMatrix 1 j+
    ConifoldField.embed (coefficients 2)*fundamentalMatrix 2 j+
    ConifoldField.embed (coefficients 3)*(fundamentalMatrix 2 j)′ = 0 := by
  have hinv := congrArg ConifoldField.embed leading_inverse
  rw [map_mul,map_one] at hinv
  rw [derivative_two]
  linear_combination
    -(ConifoldField.embed (coefficients 0)*fundamentalMatrix 0 j+
      ConifoldField.embed (coefficients 1)*fundamentalMatrix 1 j+
      ConifoldField.embed (coefficients 2)*fundamentalMatrix 2 j)*hinv

end
end BinomialPowerSums.QuarticAtFifthConifold
