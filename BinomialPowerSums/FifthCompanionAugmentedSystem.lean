import BinomialPowerSums.FifthCompanionAffineSystem
import BinomialPowerSums.FifthSolutionRingComparison
import BinomialPowerSums.DifferentialAffineMatrix

/-!
# An actual augmented fundamental matrix for the fifth-power companions

The homogeneous fourth-order system and the first four derivatives of
the two positive canonical companions form a six-dimensional fundamental
system over the same rational parameter field. The columns live in the
already constructed origin logarithm field.
-/

namespace BinomialPowerSums.FifthCompanionAffine

open PeriodSubquotient RelativePeriodAlgebra FifthComplex CompanionJets PrimeJet Companions
open DifferentialMatrix
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra FifthComplex.parameter
attribute [local instance] rationalDifferentialAlgebra logarithmAlgebra
attribute [local instance] rationalLogarithmTower laurentLogarithmTower logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.inclusionAlgebra
attribute [local instance] FifthSolutionField.baseInclusionTower FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionField.inclusionDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance : Differential L := ⟨laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

/-- The actual jet functional in the origin logarithm field. -/
def functional (u : ℕ → ℚ) : FifthComplex.Module →ₗ[K] E :=
  (IsScalarTower.toAlgHom K L E).toLinearMap.comp (jetFunctional u)

@[simp] theorem functional_apply (u : ℕ → ℚ) (v : FifthComplex.Module) :
    functional u v = QuarticJet.Frobenius.coefficient (jetFunctional u v) := rfl

@[simp] theorem functional_single (u : ℕ → ℚ) (i : Fin 4) :
    functional u (Pi.single i 1) = QuarticJet.Frobenius.coefficient (jet u i.val) := by
  rw [functional_apply]
  congr 1
  simp [jetFunctional,Pi.single_apply]

/-- Every canonical companion has a rational inhomogeneous defect in
the common logarithm field. -/
theorem companion_log_defect_rational (j : Fin 3) (v : FifthComplex.Module) :
    ∃ b : K, (functional (ordinaryCompanion 5 j.val) v)′-
        functional (ordinaryCompanion 5 j.val) (connection.deriv v) = algebraMap K E b := by
  obtain ⟨b,hb⟩ := companion_defect_rational j v
  refine ⟨b,?_⟩
  simp only [functional_apply]
  rw [show (QuarticJet.Frobenius.coefficient
      (jetFunctional (ordinaryCompanion 5 j.val) v))′ =
      QuarticJet.Frobenius.coefficient
        (laurentD (jetFunctional (ordinaryCompanion 5 j.val) v)) from
      FormalLog.derivative_coefficient L QuarticJet.x⁻¹ _]
  rw [← map_sub,hb]
  rfl

/-- Formal origin monodromy fixes every actual companion jet-functional. -/
theorem companion_origin_fixed (j : Fin 3) (v : FifthComplex.Module) :
    FifthComplex.turn (functional (ordinaryCompanion 5 j.val) v) =
      functional (ordinaryCompanion 5 j.val) v := by
  rw [functional_apply]
  exact FormalLog.turn_coefficient L _

/-- Differential automorphism differences of an inhomogeneous companion
functional solve the actual homogeneous fifth-power connection. -/
theorem companion_automorphism_difference (j : Fin 3) (σ : E ≃ₐ[K] E)
    (hσ : ∀ x : E, (σ x)′ = σ x′) :
    connection.IsSolution
      (σ.toLinearMap.comp (functional (ordinaryCompanion 5 j.val))-
        functional (ordinaryCompanion 5 j.val)) := by
  intro v
  change (σ (functional (ordinaryCompanion 5 j.val) v)-
      functional (ordinaryCompanion 5 j.val) v)′ = _
  rw [map_sub,hσ]
  obtain ⟨b,hb⟩ := companion_log_defect_rational j v
  rw [sub_eq_iff_eq_add.mp hb,map_add,σ.commutes]
  change algebraMap K E b+σ (functional (ordinaryCompanion 5 j.val) (connection.deriv v))-
      (algebraMap K E b+
        functional (ordinaryCompanion 5 j.val) (connection.deriv v)) =
      σ (functional (ordinaryCompanion 5 j.val) (connection.deriv v))-
        functional (ordinaryCompanion 5 j.val) (connection.deriv v)
  ring

/-- The rational forcing matrix, chosen from the proved rational defects. -/
def forcing : Matrix (Fin 4) (Fin 2) K := fun i j ↦
  (companion_log_defect_rational j.succ (Pi.single i 1)).choose

theorem forcing_value (i : Fin 4) (j : Fin 2) :
    (functional (ordinaryCompanion 5 j.succ.val) (Pi.single i 1))′-
      functional (ordinaryCompanion 5 j.succ.val) (connection.deriv (Pi.single i 1)) =
        algebraMap K E (forcing i j) :=
  (companion_log_defect_rational j.succ (Pi.single i 1)).choose_spec

/-- The eight actual companion jet entries. -/
def companionMatrix : Matrix (Fin 4) (Fin 2) E :=
  fun i j ↦ functional (ordinaryCompanion 5 j.succ.val) (Pi.single i 1)

theorem functional_basis_expansion (u : ℕ → ℚ) (v : FifthComplex.Module) :
    functional u v = ∑ k : Fin 4,
      algebraMap K E (v k)*functional u (Pi.single k 1) := by
  rw [functional_apply]
  simp only [jetFunctional,LinearMap.coe_mk,AddHom.coe_mk,functional_single]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul]
  rfl

/-- The actual companion columns satisfy the same homogeneous matrix,
with the proved rational forcing terms. -/
theorem companionMatrix_equation :
    (fun i j ↦ (companionMatrix i j)′) =
      FifthSolutionField.systemMatrix.map (algebraMap K E)*companionMatrix+
        forcing.map (algebraMap K E) := by
  ext i j
  have h := sub_eq_iff_eq_add.mp (forcing_value i j)
  rw [functional_basis_expansion _ (connection.deriv (Pi.single i 1))] at h
  simpa only [companionMatrix,Matrix.add_apply,Matrix.mul_apply,Matrix.map_apply,
    FifthSolutionField.systemMatrix,add_comm] using h

/-- The existing ordinary-derivative Wronskian in the ambient field. -/
def homogeneousUnit : (Matrix (Fin 4) (Fin 4) E)ˣ :=
  mapUnit FifthSolutionField.field.val.toRingHom FifthSolutionRingComparison.originUnit

theorem homogeneousUnit_equation :
    derivative (homogeneousUnit : Matrix (Fin 4) (Fin 4) E) =
      FifthSolutionField.systemMatrix.map (algebraMap K E)*homogeneousUnit := by
  rw [homogeneousUnit,mapUnit_val,derivative_map _ (fun _ ↦ rfl),
    FifthSolutionRingComparison.origin_equation,Matrix.map_mul]
  congr 1

/-- The six-by-six fundamental matrix containing the two actual
positive companion columns. -/
def augmentedUnit : (Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) E)ˣ :=
  affineUnit homogeneousUnit companionMatrix

/-- The augmented differential system has coefficients in ℂ(z). -/
def augmentedSystem : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) K :=
  Matrix.fromBlocks FifthSolutionField.systemMatrix forcing 0 0

theorem augmentedUnit_equation :
    derivative (augmentedUnit : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) E) =
      augmentedSystem.map (algebraMap K E)*augmentedUnit :=
  affineUnit_equation FifthSolutionField.systemMatrix forcing homogeneousUnit companionMatrix
    homogeneousUnit_equation companionMatrix_equation

end
end BinomialPowerSums.FifthCompanionAffine
