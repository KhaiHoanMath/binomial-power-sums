import BinomialPowerSums.FifthConifoldCoordinates
import BinomialPowerSums.SymplecticVectorOrbit
import Mathlib.Tactic.LinearCombination

/-!
# Actual symplectic transvections in the fifth-power differential Galois image

The full conifold translation group is expressed as symplectic
transvections for the certified origin Gram form. The axis is a nonzero
constant vector, and every complex transvection parameter occurs in the
actual differential automorphism group.
-/

namespace BinomialPowerSums.FifthConifoldCoordinates

open FifthConifoldTranslations
noncomputable section
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.constantAlgebra
attribute [local instance] FifthSolutionField.constantTower
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000

abbrev symplecticForm : LinearMap.BilinForm ℂ Vector :=
  FifthSymplectic.Solutions.complexGram.toBilin'

theorem actionMatrix_preserves (σ : FifthSolutionField.Automorphism) (x y : Vector) :
    symplecticForm ((FifthSolutionField.actionMatrix σ).mulVec x)
      ((FifthSolutionField.actionMatrix σ).mulVec y) = symplecticForm x y := by
  have he : symplecticForm.comp (FifthSolutionField.actionMatrix σ).toLin'
      (FifthSolutionField.actionMatrix σ).toLin' = symplecticForm := by
    rw [Matrix.toBilin'_comp,FifthSolutionField.actionMatrix_symplectic]
  exact congrArg (fun B : LinearMap.BilinForm ℂ Vector => B x y) he

private theorem coefficient_pairing (y : Vector) :
    logarithmicCoefficient y * symplecticForm vanishingVector
      (coordinateEquiv FifthLocal.ConifoldModule.logarithmicPoint) =
        symplecticForm vanishingVector y := by
  have hs := actionMatrix_preserves (conifoldTranslation 1)
    (coordinateEquiv FifthLocal.ConifoldModule.logarithmicPoint) y
  rw [actionMatrix_mulVec,actionMatrix_mulVec,nilpotentMap_at_logarithmicPoint,
    nilpotentMap_formula] at hs
  simp only [one_smul,LinearMap.map_add,LinearMap.map_smul,LinearMap.add_apply,
    smul_eq_mul,FifthSymplectic.Solutions.complexGram_alternating vanishingVector,
    mul_zero,add_zero] at hs
  have hn := FifthSymplectic.Solutions.complexGram_alternating.neg_eq
    vanishingVector (coordinateEquiv FifthLocal.ConifoldModule.logarithmicPoint)
  change -symplecticForm vanishingVector
    (coordinateEquiv FifthLocal.ConifoldModule.logarithmicPoint) =
      symplecticForm (coordinateEquiv FifthLocal.ConifoldModule.logarithmicPoint)
        vanishingVector at hn
  rw [← hn] at hs
  linear_combination -hs

theorem vanishing_pairing_ne_zero :
    symplecticForm vanishingVector
      (coordinateEquiv FifthLocal.ConifoldModule.logarithmicPoint) ≠ 0 := by
  intro hz
  apply vanishingVector_ne_zero
  apply FifthSymplectic.Solutions.complexGram_nondegenerate.1
  intro y
  rw [← coefficient_pairing,hz,mul_zero]

/-- The nonzero normalization relating logarithmic coefficient and symplectic pairing. -/
def transvectionScale : ℂ :=
  (symplecticForm vanishingVector
    (coordinateEquiv FifthLocal.ConifoldModule.logarithmicPoint))⁻¹

theorem transvectionScale_ne_zero : transvectionScale ≠ 0 :=
  inv_ne_zero vanishing_pairing_ne_zero

theorem logarithmicCoefficient_eq_pairing (x : Vector) :
    logarithmicCoefficient x = transvectionScale * symplecticForm vanishingVector x := by
  rw [transvectionScale,mul_comm,← div_eq_mul_inv]
  exact (eq_div_iff vanishing_pairing_ne_zero).mpr (coefficient_pairing x)

/-- The full complex conifold flow is the exact symplectic transvection
flow in the original, certified fundamental basis. -/
theorem actionMatrix_transvection (t : ℂ) (x : Vector) :
    (FifthSolutionField.actionMatrix (conifoldTranslation t)).mulVec x =
      SymplecticVectorOrbit.transvection symplecticForm
        FifthSymplectic.Solutions.complexGram_alternating vanishingVector
        (t * transvectionScale) x := by
  rw [actionMatrix_mulVec,nilpotentMap_formula,logarithmicCoefficient_eq_pairing,
    SymplecticVectorOrbit.transvection_apply,smul_smul,mul_assoc]

/-- Every transvection parameter on the proved nonzero conifold axis is
realized by a genuine differential automorphism of the actual solution field. -/
theorem full_transvection_subgroup (t : ℂ) :
    ∃ σ : FifthSolutionField.Automorphism, ∀ x : Vector,
      (FifthSolutionField.actionMatrix σ).mulVec x =
        SymplecticVectorOrbit.transvection symplecticForm
          FifthSymplectic.Solutions.complexGram_alternating vanishingVector t x := by
  refine ⟨conifoldTranslation (t / transvectionScale),fun x => ?_⟩
  rw [actionMatrix_transvection,div_mul_cancel₀ t transvectionScale_ne_zero]

theorem conjugate_axis_ne_zero (σ : FifthSolutionField.Automorphism) :
    (FifthSolutionField.actionMatrix σ).mulVec vanishingVector ≠ 0 := by
  intro hz
  apply vanishingVector_ne_zero
  have h := congrArg (FifthSolutionField.actionMatrix σ⁻¹).mulVec hz
  rw [Matrix.mulVec_mulVec,FifthSolutionField.actionMatrix_inverse_mul,
    Matrix.one_mulVec,Matrix.mulVec_zero] at h
  exact h

/-- All conjugate conifold axes carry the full complex transvection group. -/
theorem conjugate_transvection_subgroup (σ : FifthSolutionField.Automorphism) (t : ℂ) :
    ∃ τ : FifthSolutionField.Automorphism, ∀ x : Vector,
      (FifthSolutionField.actionMatrix τ).mulVec x =
        SymplecticVectorOrbit.transvection symplecticForm
          FifthSymplectic.Solutions.complexGram_alternating
          ((FifthSolutionField.actionMatrix σ).mulVec vanishingVector) t x := by
  obtain ⟨τ,hτ⟩ := full_transvection_subgroup t
  refine ⟨σ*τ*σ⁻¹,fun x => ?_⟩
  rw [FifthSolutionField.actionMatrix_mul,FifthSolutionField.actionMatrix_mul,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hτ,
    SymplecticVectorOrbit.transvection_apply,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.mulVec_mulVec,FifthSolutionField.actionMatrix_mul_inverse,Matrix.one_mulVec,
    SymplecticVectorOrbit.transvection_apply]
  have hp := actionMatrix_preserves σ vanishingVector
    ((FifthSolutionField.actionMatrix σ⁻¹).mulVec x)
  rw [Matrix.mulVec_mulVec,FifthSolutionField.actionMatrix_mul_inverse,Matrix.one_mulVec] at hp
  rw [hp]

end
end BinomialPowerSums.FifthConifoldCoordinates
