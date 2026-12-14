import BinomialPowerSums.FifthJointSolutionField
import BinomialPowerSums.FifthOrbitCriterion

/-!
# Comparing the lower derivative field with its solution-field factor

The generated lower factor in the joint field maps onto the constructed
origin lower field. The actual earlier Laurent derivative field embeds
in that factor. This gives a precise scalar-transport bridge from column
independence in the joint solution field to actual seed derivatives.
-/

namespace BinomialPowerSums.FifthLowerFieldComparison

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

local instance lowerComparisonLaurentDifferential : Differential L := ⟨CompanionJets.laurentD⟩
local instance lowerComparisonLogDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance lowerComparisonLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

def ambientInclusion : Joint →ₐ[K] E :=
  FifthJointSolutionField.field.val.restrictScalars K

local instance lowerComparisonLowerBaseAlgebra : Algebra K lowerField :=
  lowerField.toSubalgebra.algebra
local instance lowerComparisonLowerBaseModule : _root_.Module K lowerField :=
  @Algebra.toModule K lowerField _ _ lowerComparisonLowerBaseAlgebra
local instance lowerComparisonLowerInclusionAlgebra : Algebra lowerField Joint :=
  lowerField.toAlgebra
local instance lowerComparisonImageBaseAlgebra : Algebra K (lowerField.map ambientInclusion) :=
  (lowerField.map ambientInclusion).toSubalgebra.algebra
local instance lowerComparisonImageBaseModule : _root_.Module K (lowerField.map ambientInclusion) :=
  @Algebra.toModule K (lowerField.map ambientInclusion) _ _ lowerComparisonImageBaseAlgebra

theorem ambientInclusion_fifth (x : F) :
    ambientInclusion (algebraMap F Joint x) = algebraMap F E x :=
  FifthJointSolutionField.field.val.commutes x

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
  change ambientInclusion ((lowerBaseMap x : lowerField) : Joint) = _
  have h := (IntermediateField.equivMap lowerField ambientInclusion).apply_symm_apply
    (lowerBaseImage x)
  simpa only [IntermediateField.coe_equivMap_apply] using
    congrArg (fun y : lowerField.map ambientInclusion => (y : E)) h

def lowerAmbientInclusion : Joint →ₐ[lowerField] E :=
  { ambientInclusion.toRingHom with commutes' := fun _ => rfl }

/-- The actual seed and its first three derivatives are independent
over every derivative of all five earlier companions. -/
theorem independent_of_scaled_seed_column
    (hi_input : AlgebraicIndependent lowerField (fun i : Fin 4 => algebraMap F Joint
      (algebraMap K F (1/6 : K) * FifthSolutionField.fundamentalMatrix i 3))) :
    AlgebraicIndependent (CompanionJets.jetField QuarticJet.triple)
      (fun i : Fin 4 => FifthComplex.complexJet i.val) := by
  have hi := hi_input.map'
    (f := lowerAmbientInclusion) lowerAmbientInclusion.injective
  have he (i : Fin 4) :
      lowerAmbientInclusion (algebraMap F Joint
        (algebraMap K F (1/6 : K) * FifthSolutionField.fundamentalMatrix i 3)) =
      QuarticJet.Frobenius.coefficient (FifthComplex.complexJet i.val) := by
    change ambientInclusion (algebraMap F Joint
      (algebraMap K F (1/6 : K) * FifthSolutionField.fundamentalMatrix i 3)) = _
    rw [ambientInclusion_fifth,map_mul,← IsScalarTower.algebraMap_apply K F E]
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
end BinomialPowerSums.FifthLowerFieldComparison
