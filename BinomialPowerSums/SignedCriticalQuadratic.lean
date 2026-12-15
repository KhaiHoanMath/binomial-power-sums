import BinomialPowerSums.SeedJordanOrthogonalOne
import BinomialPowerSums.SeedClassical

/-! # The two central-binomial systems in the classical-image formulation

In dimension one, the negative sign in the Galois image itself gives a
rank-one variation. This includes the base case in the same statement
as every higher symplectic and orthogonal group.
-/

namespace BinomialPowerSums.SeedGalois

open FifthComplex SeedJordan SeedJordanQuadratic
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

private theorem central_variation {F : Type} [Field F] [Algebra K F] [Algebra ℂ F]
    [IsScalarTower ℂ K F] [Differential F] [DifferentialAlgebra K F]
    (B : Frame 1 F)
    (h : ∀ A : MatrixOne, (∃ σ, B.closed.actionMatrix σ = A) ↔ A.transpose * A = 1) :
    RankOneVariation B.image := by
  obtain ⟨σ,hσ⟩ := (h (-1)).mpr (by simp)
  have ht (x : Fin 1 → ℂ) : B.closed.linearAction σ x = -x := by
    change (B.closed.actionMatrix σ).mulVec x = _
    rw [hσ,Matrix.neg_mulVec,Matrix.one_mulVec]
  refine ⟨_,⟨σ,rfl⟩,?_,1,one_ne_zero,fun x => ⟨-x 0 - x 0,?_⟩⟩
  · intro he
    have hm := ht 1
    rw [he] at hm
    exact neg_ne_self.mpr (one_ne_zero : (1 : Fin 1 → ℂ) ≠ 0) hm.symm
  rw [ht]
  funext i
  simp [Subsingleton.elim i 0]

local instance quadraticCharL : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance quadraticDiffL : Differential L := ⟨CompanionJets.laurentD⟩

section Ordinary

attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance quadraticDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_two_image : ClassicalImage 2 (ordinaryFrame 2 (by decide)) :=
  (ordinary_image_iff_small 2 (by decide) (by decide)).mpr
    (central_variation (ordinaryFrame 2 (by decide)) ordinary_orthogonal_one)

end Ordinary

section Alternating

attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_two_image : ClassicalImage 2 (alternatingFrame 2 (by decide)) :=
  (alternating_image_iff_small 2 (by decide) (by decide)).mpr
    (central_variation (alternatingFrame 2 (by decide)) alternating_orthogonal_one)

end Alternating
end
end BinomialPowerSums.SeedGalois
