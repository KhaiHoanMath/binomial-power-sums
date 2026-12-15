import BinomialPowerSums.QuarticCompanionOriginContinuation
import BinomialPowerSums.FifthConifoldOrdinaryPointContinuation
import BinomialPowerSums.FifthConifoldTranslations

/-!
# A complete augmented quartic system at the fifth-power conifold

The actual companion forcing is polynomial.  Therefore the augmented
rank-four system is ordinary at `z = 1/32`, just as its homogeneous
rank-three part is. Its complete local fundamental matrix is log-free
and fixed by every complex conifold translation.
-/

namespace BinomialPowerSums.QuarticCompanionAffine.Conifold

open RelativePeriodAlgebra FifthComplex FifthLocal DifferentialMatrix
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
set_option maxHeartbeats 600000

abbrev LocalField := ConifoldField.Field
local instance : Differential LocalField := ⟨ConifoldField.originalDerivative⟩
local instance : CharZero LocalField :=
  charZero_of_injective_algebraMap (algebraMap ℂ LocalField).injective

theorem embed_C (c : ℂ) :
    ConifoldField.embed (PowerSeries.C c) = algebraMap ℂ LocalField c := by
  have he : PrimeJet.emb (PowerSeries.C c) = algebraMap ℂ ConifoldField.Laurent c := by
    rw [LaurentSeries.algebraMap_apply]
    exact PowerSeries.coe_C c
  change algebraMap ConifoldField.Laurent LocalField (PrimeJet.emb (PowerSeries.C c)) = _
  rw [he]
  exact (IsScalarTower.algebraMap_apply ℂ ConifoldField.Laurent LocalField c).symm

theorem parameter_map : algebraMap K LocalField (RatFunc.X : K) =
    ConifoldField.embed QuarticAtFifthConifold.parameterSeries := by
  have hx : algebraMap QK K (RatFunc.X : QK) = (RatFunc.X : K) := by
    change PrincipalAnnihilator.ofRational (algebraMap (Polynomial ℚ) QK Polynomial.X) = _
    rw [PrincipalAnnihilator.ofRational_poly]
    simp
  rw [← hx, ← IsScalarTower.algebraMap_apply QK K LocalField]
  change ConifoldField.coefficient (ConifoldModule.baseMap RatFunc.X) =
    ConifoldField.coefficient (PrimeJet.emb QuarticAtFifthConifold.parameterSeries)
  have h := congrArg ConifoldField.coefficient
    (ConifoldModule.baseMap_polynomial (Polynomial.X : Polynomial ℚ))
  simpa only [RatFunc.algebraMap_X, Polynomial.map_X, Polynomial.X_comp,
    QuarticAtFifthConifold.parameterSeries, Polynomial.coe_mul, Polynomial.coe_add,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one] using h

theorem coefficients_map (i : Fin 4) :
    algebraMap K LocalField (scalarCoefficients i) =
      ConifoldField.embed (QuarticAtFifthConifold.coefficients i) := by
  rw [scalarCoefficients_rational, ← IsScalarTower.algebraMap_apply QK K LocalField,
    QuarticAtFifthConifold.coefficients_embed]

def forcingSeries : ℂ⟦X⟧ :=
  QuarticAtFifthConifold.parameterSeries * PowerSeries.C (discrepancy 1 : ℂ)

theorem forcing_map : algebraMap K LocalField (forcingPolynomial 1) =
    ConifoldField.embed forcingSeries := by
  have he : forcingPolynomial 1 = (RatFunc.X : K) * algebraMap ℂ K (discrepancy 1 : ℂ) := by
    simp [forcingPolynomial, RatFunc.algebraMap_eq_C]
  rw [he, map_mul, parameter_map, ← IsScalarTower.algebraMap_apply ℂ K LocalField]
  simp only [forcingSeries, map_mul, embed_C]

theorem leading_embed_ne_zero :
    ConifoldField.embed (QuarticAtFifthConifold.coefficients 3) ≠ 0 := by
  rw [← coefficients_map]
  exact (map_ne_zero_iff _ (algebraMap K LocalField).injective).mpr
    scalarCoefficients_leading_ne_zero

theorem leading_inverse_map :
    ConifoldField.embed ((QuarticAtFifthConifold.coefficients 3)⁻¹) =
      (ConifoldField.embed (QuarticAtFifthConifold.coefficients 3))⁻¹ := by
  apply mul_left_cancel₀ leading_embed_ne_zero
  rw [mul_inv_cancel₀ leading_embed_ne_zero, ← map_mul,
    QuarticAtFifthConifold.leading_inverse, map_one]

def localForcing : Matrix (Fin 3) (Fin 1) ℂ⟦X⟧ := fun i _ =>
  ![0, 0, PowerSeries.C (1/32) * forcingSeries *
    (QuarticAtFifthConifold.coefficients 3)⁻¹] i

def localMatrix : Matrix Index Index ℂ⟦X⟧ :=
  Matrix.fromBlocks QuarticAtFifthConifold.localMatrix localForcing 0 0

theorem localMatrix_map :
    (32 : LocalField) • localMatrix.map ConifoldField.embed =
      augmentedMatrix.map (algebraMap K LocalField) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change 32 * ConifoldField.embed (QuarticAtFifthConifold.localMatrix i j) =
        algebraMap K LocalField (systemMatrix i j)
      fin_cases i <;> fin_cases j <;>
        simp [QuarticAtFifthConifold.localMatrix, systemMatrix, ThirdOrderAffine.system,
          map_mul, map_neg, map_inv₀, map_div₀, map_ofNat, embed_C, coefficients_map,
          leading_inverse_map] <;> field_simp [leading_embed_ne_zero] <;> ring
    | inr j =>
      change 32 * ConifoldField.embed (localForcing i j) =
        algebraMap K LocalField (forcingColumn i j)
      fin_cases i <;>
        simp [localForcing, forcingColumn, ThirdOrderAffine.forcing, map_mul, map_div₀,
          map_ofNat, embed_C, coefficients_map, forcing_map, leading_inverse_map] <;>
        field_simp [leading_embed_ne_zero] <;> ring
  | inr i =>
    cases j <;> simp [localMatrix, augmentedMatrix, Matrix.map_apply, Matrix.smul_apply,
      Matrix.fromBlocks, smul_eq_mul]

def fundamentalUnit : (Matrix Index Index LocalField)ˣ :=
  FifthConifoldOrdinaryPoint.fundamentalUnit localMatrix

theorem equation : derivative (fundamentalUnit : Matrix Index Index LocalField) =
    augmentedMatrix.map (algebraMap K LocalField) * fundamentalUnit := by
  rw [fundamentalUnit, FifthConifoldOrdinaryPoint.fundamentalUnit_val,
    FifthConifoldOrdinaryPoint.equation, localMatrix_map]

theorem translation_fixed (t : ℂ) (i j : Index) :
    FifthConifoldTranslations.ambientTranslation t (fundamentalUnit.val i j) =
      fundamentalUnit.val i j := by
  rw [fundamentalUnit, FifthConifoldOrdinaryPoint.fundamentalUnit_val]
  exact FifthConifoldOrdinaryPoint.fixed_by_coefficient_automorphism
    (FifthConifoldTranslations.ambientTranslation t).toRingEquiv
    (FifthConifoldTranslations.ambientTranslation_coefficient t) localMatrix i j

end
end BinomialPowerSums.QuarticCompanionAffine.Conifold
