import BinomialPowerSums.SeedGaloisOrigin
import BinomialPowerSums.SeedGaloisDeterminant
import BinomialPowerSums.SeedJordanSLCubic
import BinomialPowerSums.SeedMixtureCubics
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The full differential Galois groups of the two cubic seeds

The weighted Wronskian is constant. Irreducibility and the logarithmic
turn at zero supply two independent transvection axes. Their parameter
groups are obtained by interpolation in the generated differential field.
Both actions thus identify the actual Galois group over ℂ(z) with SL₂(ℂ).
-/

namespace BinomialPowerSums.SeedGalois

open FifthComplex SeedJordan SeedFactorialContinuation SeedScalarProductRankContinuation
  ComplexSeed
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 5000

local instance cubicCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance cubicDiffL : Differential L := ⟨CompanionJets.laurentD⟩

attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower

section
variable {F : Type} [Field F] [Algebra K F] [Algebra ℂ F] [IsScalarTower ℂ K F]
    [Differential F] [DifferentialAlgebra K F] (B : Frame 2 F)

def FullSL : Prop :=
  ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (∃ σ,B.closed.actionMatrix σ = M) ↔ M.det = 1

/-- The isomorphism sends each automorphism to its matrix on solutions. -/
def slEquiv (h : FullSL B) :
    automorphisms B.Extension ≃* Matrix.SpecialLinearGroup (Fin 2) ℂ := by
  let f : automorphisms B.Extension →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    { toFun := fun σ => ⟨B.closed.actionMatrix σ,(h _).mp ⟨σ,rfl⟩⟩
      map_one' := Subtype.ext B.closed.actionMatrix_one
      map_mul' := fun σ τ => Subtype.ext (B.closed.actionMatrix_mul σ τ) }
  apply MulEquiv.ofBijective f
  constructor
  · intro σ τ he
    exact B.closed.faithful B.closed_generates (Units.ext (congrArg Subtype.val he))
  · intro M
    obtain ⟨σ,hσ⟩ := (h M.val).mpr M.prop
    exact ⟨σ,Subtype.ext hσ⟩

end

section Ordinary

attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance cubicDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_cubic : FullSL (ordinaryFrame 3 (by decide)) := by
  let B : Frame 2 E := ordinaryFrame 3 (by decide)
  have hd : ∀ σ,(B.closed.actionMatrix σ).det = 1 :=
    self_adjoint_det (ordinary_least 3 (by decide)) B.closed rfl
      SeedMixture.ordinary_self_adjoint
  intro M
  refine ⟨?_,(ordinary_galois 3 (by decide)).ordinary_cubic_sl_two hd M⟩
  rintro ⟨σ,rfl⟩
  exact hd σ

def ordinaryCubicEquiv :
    automorphisms (ordinaryFrame 3 (by decide)).Extension ≃*
      Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  slEquiv _ ordinary_cubic

end Ordinary

section Alternating

attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_cubic : FullSL (alternatingFrame 3 (by decide)) := by
  let B : Frame 2 E := alternatingFrame 3 (by decide)
  have hd : ∀ σ,(B.closed.actionMatrix σ).det = 1 :=
    self_adjoint_det (alternating_least 3 (by decide)) B.closed rfl
      SeedMixture.alternating_self_adjoint
  intro M
  refine ⟨?_,(alternating_galois 3 (by decide)).alternating_cubic_sl_two hd M⟩
  rintro ⟨σ,rfl⟩
  exact hd σ

def alternatingCubicEquiv :
    automorphisms (alternatingFrame 3 (by decide)).Extension ≃*
      Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  slEquiv _ alternating_cubic

end Alternating
end
end BinomialPowerSums.SeedGalois
