import BinomialPowerSums.SeedConifoldHorizontal

/-!
# A criterion for descending a pairing to the solution space

A formula on the full linear dual of the Taylor field need only depend
on the jets in a prescribed finite span. We express the dependence by
preservation of relations stable under sums, products, and coefficients
rational in x. This accommodates automorphisms which act on a proper
subfield of the logarithm field.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan FifthComplex
open scoped Differential LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 5000


open ComplexSeed QuarticJet.Frobenius
local instance critCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance critDiffL : Differential L := ⟨CompanionJets.laurentD⟩
local instance critDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
attribute [local instance 2300] graphModule
attribute [local instance 2301] graphSMul

structure PairingCriterion (n : ℕ) (s : Fin n → L) (B : LinearMap.BilinForm E (L →ₗ[K] E)) :
    Prop where
  nonzero : ∃ φ ψ, B φ ψ ≠ 0
  constant : ∀ φ ψ : L →ₗ[K] E,
    (∀ x ∈ Submodule.span K (Set.range s),
      φ (CompanionJets.laurentD x) = QuarticJet.Frobenius.logDerivative (φ x)) →
    (∀ x ∈ Submodule.span K (Set.range s),
      ψ (CompanionJets.laurentD x) = QuarticJet.Frobenius.logDerivative (ψ x)) →
    ∃ c : ℂ, B φ ψ = algebraMap ℂ E c
  natural : ∀ (R : E → E → Prop),
    (∀ a : K, R (algebraMap K E a) (algebraMap K E a)) →
    (∀ x y u v, R x y → R u v → R (x+u) (y+v)) →
    (∀ x y u v, R x y → R u v → R (x*u) (y*v)) →
    ∀ φ ψ φ' ψ' : L →ₗ[K] E,
    (∀ x ∈ Submodule.span K (Set.range s), R (φ x) (φ' x)) →
    (∀ x ∈ Submodule.span K (Set.range s), R (ψ x) (ψ' x)) →
    R (B φ ψ) (B φ' ψ')

end
end BinomialPowerSums.SeedGalois
