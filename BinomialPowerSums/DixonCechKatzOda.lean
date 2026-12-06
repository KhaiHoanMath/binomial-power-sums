import BinomialPowerSums.DixonCechRepresentatives
import BinomialPowerSums.TwoChartKatzOdaBoundary

/-! # The Katz–Oda boundary on the proper elliptic cover

Representing the proper two-chart elliptic connection by parameter vector
fields gives its value on every cocycle: lift to absolute forms, apply the
total differential, and take the parameter coefficients. The period and its
finite corrections therefore use this explicit Katz–Oda boundary.
-/
namespace BinomialPowerSums.DixonElliptic.ProperCech
open KaehlerLie TwoChartCartan TwoChartKatzOda RelativePeriodAlgebra
open scoped KaehlerDifferential Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter

private instance rationalA : Algebra ℚ A := ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra
private instance rationalB : Algebra ℚ B := ((algebraMap K B).comp (algebraMap ℚ K)).toAlgebra
private instance towerA : IsScalarTower ℚ K A := IsScalarTower.of_algebraMap_eq' rfl
private instance towerB : IsScalarTower ℚ K B := IsScalarTower.of_algebraMap_eq' rfl

/-- The chosen proper-chart connection is given on every representative
by the absolute de Rham differential of chart lifts, including its overlap
term. The output is a cocycle in the very same proper two-chart complex. -/
theorem connection_from_absolute :
    ∃ (L R : Lift K A) (O : Lift K B), ∀ z : LinearMap.ker (coboundary left right),
      ∃ hz : boundaryCoefficient left right L R O z ∈ LinearMap.ker (coboundary left right),
        connection.deriv (Submodule.Quotient.mk z) =
          Submodule.Quotient.mk ⟨boundaryCoefficient left right L R O z,hz⟩ := by
  obtain ⟨L,R,O,hl,h⟩ := exists_parameter_lifts
  let T := cechLifts left right L R O hl w (FullAffine.span_invariant t Affine.generic_discriminant)
  refine ⟨L,R,O,?_⟩
  intro z
  have e : boundaryCoefficient left right L R O z = T.degreeOne.deriv z.val :=
    boundaryCoefficient_eq left right L R O hl w (FullAffine.span_invariant t Affine.generic_discriminant) z
  have hz : boundaryCoefficient left right L R O z ∈ LinearMap.ker (coboundary left right) := by
    rw [LinearMap.mem_ker,e,T.coboundary_horizontal,z.property,map_zero]
  refine ⟨hz,?_⟩
  rw [h]
  apply congrArg Submodule.Quotient.mk
  exact Subtype.ext e.symm

end
end BinomialPowerSums.DixonElliptic.ProperCech
