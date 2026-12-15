import BinomialPowerSums.JetAffineSingletonFour
import BinomialPowerSums.OrdinaryCriticalPoint
import BinomialPowerSums.SeedGaloisCubics

/-!
# The low ranks in the same classical-image interface

For both cubics take the elementary unipotent matrix in the known
SL₂ image. At the ordinary quartic the Pascal certificate gives a
simple leading zero at 1/16 with indicial exponent 1/2.
-/

namespace BinomialPowerSums.SeedGalois

open PascalRows PascalRows.Ordinary ComplexSeed FifthComplex SeedJordan
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 5000

theorem FullSL.variation {F : Type} [Field F] [Algebra K F] [Algebra ℂ F]
    [IsScalarTower ℂ K F] [Differential F] [DifferentialAlgebra K F]
    {B : Frame 2 F} (hg : FullSL B) : RankOneVariation B.image := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![1,1;0,1]
  obtain ⟨σ,hσ⟩ := (hg M).mpr (by simp [M,Matrix.det_fin_two])
  let v : Fin 2 → ℂ := ![1,0]
  have hv : v ≠ 0 := by intro h; simpa [v] using congrFun h 0
  have ht (x : Fin 2 → ℂ) : B.closed.linearAction σ x - x = x 1 • v := by
    change (B.closed.actionMatrix σ).mulVec x - x = _
    rw [hσ]
    ext j
    fin_cases j <;> simp [M,v,dotProduct,Fin.sum_univ_two]
  refine ⟨_,⟨σ,rfl⟩,?_,v,hv,fun x => ⟨_,ht x⟩⟩
  intro he
  have hm := ht ![0,1]
  rw [he] at hm
  simp at hm
  exact hv hm.symm

local instance smallCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance smallDiffL : Differential L := ⟨CompanionJets.laurentD⟩

section Ordinary
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance smallDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_three_image : ClassicalImage 3 (ordinaryFrame 3 (by decide)) :=
  (ordinary_image_iff_small 3 (by decide) (by decide)).mpr ordinary_cubic.variation

theorem ordinary_four_equation :
    CriticalEquation (ordinarySeries 4) 4 3 ((16 : ℤ) : ℂ)⁻¹ :=
  critical_at_reciprocal (by decide) (by decide) Four.rows Four.equation
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ordinary_four_image : ClassicalImage 4 (ordinaryFrame 4 (by decide)) :=
  ordinary_classical_of_critical_small (by decide) ordinary_four_equation (by decide)

end Ordinary

section Signed
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_three_image : ClassicalImage 3 (alternatingFrame 3 (by decide)) :=
  (alternating_image_iff_small 3 (by decide) (by decide)).mpr alternating_cubic.variation

end Signed

end
end BinomialPowerSums.SeedGalois
