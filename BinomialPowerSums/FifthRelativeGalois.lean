import BinomialPowerSums.FifthLowerFieldComparison
import BinomialPowerSums.FifthJointConifold
import BinomialPowerSums.FifthRelativeOrbitCriterion

/-!
# The fifth seed over the complete earlier companion derivative field

The conifold flow fixes the entire lower solution field. Its normal
conjugates give the full fifth-column orbit over that field. Transport
through the actual origin inclusions then proves independence over the
full Laurent derivative field of the cubic, alternating cubic, and
quartic companions.
-/

namespace BinomialPowerSums.FifthRelativeGalois

open FifthComplex FifthJointSolutionField DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter FifthComplex.logarithmAlgebra
  FifthComplex.laurentLogarithmTower FifthComplex.logarithmDifferentialAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.inclusionAlgebra
  FifthSolutionField.baseInclusionTower FifthSolutionField.differential
  FifthSolutionField.differentialAlgebra FifthSolutionField.inclusionDifferentialAlgebra
  FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
attribute [local instance] FifthJointSolutionField.baseAlgebra FifthJointSolutionField.constantAlgebra
  FifthJointSolutionField.baseTower FifthJointSolutionField.constantTower
  FifthJointSolutionField.constantFifthTower FifthJointSolutionField.inclusionTower
  FifthJointSolutionField.constantInclusionTower FifthJointSolutionField.differential
  FifthJointSolutionField.baseDifferentialAlgebra FifthJointSolutionField.fifthDifferentialAlgebra
  FifthJointSolutionField.inclusionDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000
set_option maxHeartbeats 600000

local instance relativeGaloisLaurentDifferential : Differential L := ⟨CompanionJets.laurentD⟩
local instance relativeGaloisLogDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance relativeGaloisLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- Independence of the scaled actual seed column over the whole lower
Picard--Vessiot factor. -/
theorem scaled_seed_column_independent :
    AlgebraicIndependent lowerField (fun i : Fin 4 => algebraMap F Joint
      (algebraMap K F (1/6 : K) * FifthSolutionField.fundamentalMatrix i 3)) := by
  apply FifthRelativeOrbitCriterion.scaled_column_independent lowerField lowerField_stable
    ?_ ?_ 3 (1/6 : K) (by norm_num)
  · intro σ
    obtain ⟨τ,hd,hc⟩ := lift_fifth_automorphism σ
    exact ⟨τ,⟨hd,hc⟩⟩
  · intro t
    obtain ⟨τ,hd,hc,hfix⟩ := FifthJointConifold.conifold_lift t
    exact ⟨τ,⟨hd,hc⟩,hfix⟩

/-- The actual seed and its first three derivatives are independent
over every derivative of all five earlier companions. -/
theorem four_seed_jets_over_lower :
    AlgebraicIndependent (CompanionJets.jetField QuarticJet.triple)
      (fun i : Fin 4 => FifthComplex.complexJet i.val) :=
  FifthLowerFieldComparison.independent_of_scaled_seed_column scaled_seed_column_independent

end
end BinomialPowerSums.FifthRelativeGalois
