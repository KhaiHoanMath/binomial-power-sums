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

def ambientInclusion : Joint →ₐ[K] E :=
  FifthJointSolutionField.field.val.restrictScalars K

/-- The lower factor in the joint field has exactly the already
constructed lower origin field as its image. -/
theorem lowerField_map : lowerField.map ambientInclusion = LowerOriginFundamental.field := by
  change (fundamentalField (K := K) lowerUnit).map ambientInclusion =
    fundamentalField (K := K) LowerOriginFundamental.fundamental
  unfold fundamentalField
  rw [IntermediateField.adjoin_map,← Set.range_comp]
  apply congrArg (IntermediateField.adjoin K)
  apply congrArg Set.range
  funext i
  exact fundamentalUnit_coordinate LowerOriginFundamental.fundamental i

abbrev lowerLaurentField := CompanionJets.jetField QuarticJet.triple

private def lowerBaseImage : lowerLaurentField →+* lowerField.map ambientInclusion where
  toFun x := ⟨QuarticJet.Frobenius.coefficient (x : L),by
    rw [lowerField_map]
    exact LowerOriginFundamental.lower_jetField_mem x x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' x y := Subtype.ext (map_add _ (x : L) y)
  map_mul' x y := Subtype.ext (map_mul _ (x : L) y)

/-- The actual earlier Laurent derivative field embeds in the lower
solution factor, compatibly with the common origin ambient field. -/
def lowerBaseMap : lowerLaurentField →+* lowerField :=
  (IntermediateField.equivMap lowerField ambientInclusion).symm.toRingHom.comp lowerBaseImage

@[instance_reducible] def lowerAmbientAlgebra : Algebra lowerField E :=
  (ambientInclusion.toRingHom.comp lowerField.val.toRingHom).toAlgebra

attribute [local instance] lowerAmbientAlgebra

theorem lowerBaseMap_ambient (x : lowerLaurentField) :
    algebraMap lowerField E (lowerBaseMap x) = QuarticJet.Frobenius.coefficient (x : L) := by
  have h := (IntermediateField.equivMap lowerField ambientInclusion).apply_symm_apply
    (lowerBaseImage x)
  exact congrArg (fun y : lowerField.map ambientInclusion => (y : E)) h

def lowerAmbientInclusion : Joint →ₐ[lowerField] E :=
  { ambientInclusion.toRingHom with commutes' := fun _ => rfl }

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
      (fun i : Fin 4 => FifthComplex.complexJet i.val) := by
  have hi := scaled_seed_column_independent.map'
    (f := lowerAmbientInclusion) lowerAmbientInclusion.injective
  have he (i : Fin 4) :
      lowerAmbientInclusion (algebraMap F Joint
        (algebraMap K F (1/6 : K) * FifthSolutionField.fundamentalMatrix i 3)) =
      QuarticJet.Frobenius.coefficient (FifthComplex.complexJet i.val) := by
    change (algebraMap K E (1/6 : K)) *
      (FifthSolutionField.fundamentalMatrix i 3 : E) = _
    rw [FifthSolutionField.seed_column_value]
    norm_num [map_ofNat,← mul_assoc]
  simp only [Function.comp_def,he] at hi
  apply hi.of_ringHom_of_comp_eq lowerBaseMap QuarticJet.Frobenius.coefficient
    lowerBaseMap.injective
  ext x
  exact lowerBaseMap_ambient x

end
end BinomialPowerSums.FifthRelativeGalois
