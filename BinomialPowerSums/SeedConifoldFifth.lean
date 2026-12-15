import BinomialPowerSums.SeedGaloisOrigin
import BinomialPowerSums.SeedConifoldTransport
import BinomialPowerSums.SeedJordanRestriction
import BinomialPowerSums.FifthConifoldTransvection
import BinomialPowerSums.FifthComplexSpan

/-!
# Transport of the explicit fifth-power transvection

The uniform seed frame uses a basis of restored products. The fifth-power
calculation uses a separately normalized basis. Their connections coincide
in ordinary jet coordinates. Comparison carries the explicit conifold
variation into the Galois image of the uniform frame.
-/

namespace BinomialPowerSums.SeedGalois

open FifthComplex ComplexSeed FifthConifoldCoordinates
open scoped Differential RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
  FifthSolutionField.differentialAlgebra FifthSolutionField.constantAlgebra
  FifthSolutionField.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 5000

local instance fifthLinkCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance fifthLinkDiffL : Differential L := ⟨CompanionJets.laurentD⟩
local instance fifthLinkDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

private def fifthFrame : Frame 4 FifthSolutionField.Extension where
  D := FifthComplex.connection
  u := FifthSolutionField.basisFunctional
  horizontal := FifthSolutionField.basisFunctional_solution
  independent := FifthSolutionField.basisFunctional_independent
  constants := FifthSolutionField.constants

private theorem fifth_system : (ordinaryFrame 5 (by decide)).system = fifthFrame.system := by
  have hs : complexSeed = PowerSeries.mk (ordinarySeries 5) := by
    ext i
    simp [complexSeed,FifthLocal.fifthSeries,ordinarySeries]
  have hj (n : ℕ) : complexJet n = jet (ordinarySeries 5) n := by
    rw [complexJet,hs]
    rfl
  let hm : Least (ordinarySeries 5) 4 := ordinary_least 5 (by decide)
  have hco (v : Fin 4 → K) : seedMap v = (coordinates hm v).val := by
    rw [coords_value]
    change ∑ i, v i • complexJet i.val = _
    exact Finset.sum_congr rfl fun i _ => congrArg (v i • ·) (hj i.val)
  have hder (v : Fin 4 → K) :
      (SeedGalois.connection hm).deriv v = FifthComplex.connection.deriv v := by
    apply seedMap_injective
    rw [← seedMap_horizontal,hco,coords_derivative,hco]
    rfl
  exact Matrix.ext fun i j => congrFun (hder (Pi.single i 1)) j

private theorem fifth_variation : RankOneVariation fifthFrame.image := by
  obtain ⟨σ,hσ⟩ := full_transvection_subgroup 1
  let τ : automorphisms FifthSolutionField.Extension := ⟨σ.val,σ.property⟩
  have he : fifthFrame.actionMatrix τ = FifthSolutionField.actionMatrix σ := by
    ext i j
    exact congrFun (fifthFrame.actionMatrix_unique τ j _
      (FifthSolutionField.action_formula σ j)) i
  let g := fifthFrame.closed.linearAction (fifthFrame.restriction τ)
  have hg (x : Fin 4 → ℂ) : g x = x + (symplecticForm vanishingVector x) • vanishingVector := by
    change (fifthFrame.closed.actionMatrix _).mulVec x = _
    rw [Frame.actionMatrix_restriction,he,hσ,SymplecticVectorOrbit.transvection_apply,one_mul]
  refine ⟨g,⟨fifthFrame.restriction τ,rfl⟩,?_,vanishingVector,vanishingVector_ne_zero,?_⟩
  · intro h
    let x := coordinateEquiv FifthLocal.ConifoldModule.logarithmicPoint
    have h' := hg x
    rw [h] at h'
    exact smul_ne_zero vanishing_pairing_ne_zero vanishingVector_ne_zero
      (add_left_cancel ((add_zero x).trans h')).symm
  · intro x
    exact ⟨_,by rw [hg,add_sub_cancel_left]⟩

theorem ordinary_five_variation : RankOneVariation (ordinaryFrame 5 (by decide)).image :=
  Frame.transport_variation _ _ fifth_system fifth_variation

end
end BinomialPowerSums.SeedGalois
