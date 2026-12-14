import BinomialPowerSums.FifthConifoldCoordinates
import BinomialPowerSums.FifthOrbitCriterion

/-!
# Origin-fixed homogeneous fifth-power solutions

The actual origin monodromy has a one-dimensional fixed space, generated
by the actual seed column. Consequently every horizontal functional
whose values have no logarithm is a scalar multiple of the seed
functional. This is the local input needed after a rational correction
in the companion nonsplitting argument.
-/

namespace BinomialPowerSums.FifthOriginFixedSolution

open PeriodSubquotient FifthComplex FifthSolutionField FifthConifoldCoordinates
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter logarithmAlgebra laurentLogarithmTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.inclusionAlgebra
attribute [local instance] FifthSolutionField.baseInclusionTower FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
attribute [local instance] FifthSolutionField.constantInclusionTower
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000
set_option maxHeartbeats 400000

local instance fixedOriginLaurentDifferential : Differential L := ⟨CompanionJets.laurentD⟩
local instance fixedOriginLogDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance fixedOriginLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- The fixed vectors of the certified origin matrix are exactly the
last coordinate line. -/
theorem fixed_coordinates (c : Vector) (hc : originMatrix.mulVec c = c) :
    c = Pi.single 3 (c 3) := by
  have h0 : c 0 = 0 := by
    have h := congrFun hc 1
    simpa [originMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using h
  have h1 : c 1 = 0 := by
    have h := congrFun hc 2
    simpa [originMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using h
  have h2 : c 2 = 0 := by
    have h := congrFun hc 3
    simpa [originMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using h
  funext i
  fin_cases i <;> simp [h0,h1,h2]

/-- An actual homogeneous combination fixed by origin monodromy is a
scalar multiple of the seed functional. -/
theorem fixed_combination (c : Vector)
    (hc : ∀ v : FifthComplex.Module, originTurn.val (originSystem c v) = originSystem c v)
    (v : FifthComplex.Module) :
    originSystem c v = algebraMap ℂ Extension (c 3)*basisFunctional 3 v := by
  have he : (actionMatrix originTurn).mulVec c = c := by
    apply originSystem_injective
    funext w
    rw [← originSystem_action]
    exact hc w
  rw [actionMatrix_originTurn] at he
  rw [fixed_coordinates c he]
  simp [originSystem,Fin.sum_univ_succ]

/-- All horizontal functionals fixed by the actual origin turn lie in
the one-dimensional seed-functional space. -/
theorem fixed_horizontal (f : FifthComplex.Module →ₗ[K] Extension)
    (hf : connection.IsSolution f)
    (hfix : ∀ v, originTurn.val (f v) = f v) :
    ∃ c : ℂ, ∀ v, f v = algebraMap ℂ Extension c*basisFunctional 3 v := by
  obtain ⟨c,hc⟩ := Connection.constant_coordinates connection basisFunctional
    basisFunctional_solution basisFunctional_independent basisFunctional_span
    (fun a ha => (constants a).mp ha) f hf
  have hvalue (v : FifthComplex.Module) : f v = originSystem c v := hc v
  refine ⟨c 3,fun v => (hvalue v).trans (fixed_combination c ?_ v)⟩
  intro w
  rw [← hvalue]
  exact hfix w

/-- Every Laurent-valued horizontal functional of the actual fifth
module is a scalar seed functional. No origin-comparison premise is
left in the statement. -/
theorem laurent_horizontal (f : FifthComplex.Module →ₗ[K] Extension)
    (hf : connection.IsSolution f)
    (hLaurent : ∀ v, ∃ a : L, (f v : E) = QuarticJet.Frobenius.coefficient a) :
    ∃ c : ℂ, ∀ v, f v = algebraMap ℂ Extension c*basisFunctional 3 v := by
  apply fixed_horizontal f hf
  intro v
  apply Subtype.ext
  change FifthComplex.turn (f v : E) = (f v : E)
  obtain ⟨a,ha⟩ := hLaurent v
  rw [ha,FifthComplex.turn_apply,QuarticJet.Frobenius.monodromy_coefficient]

end
end BinomialPowerSums.FifthOriginFixedSolution
