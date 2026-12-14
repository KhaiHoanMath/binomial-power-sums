import BinomialPowerSums.GaloisIrreducibilityDescent
import BinomialPowerSums.FifthSolutionAutomorphisms

/-!
# Fixed-field descent and fifth-power representation irreducibility

An invariant complex subspace of the actual solution representation has
an annihilator over the generated solution field. Automorphism descent
makes this an actual subspace over ℂ(z). Horizontality makes the descended
subspace stable under the actual connection; its proved simplicity
excludes a nonzero proper annihilator.

The fixed-field theorem is the only premise of the final descent
criterion. All solution matrices and differential modules here are the
actual ones already constructed for the fifth-power series.
-/

namespace BinomialPowerSums.FifthSolutionField

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FifthComplex
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] baseAlgebra inclusionAlgebra baseInclusionTower
attribute [local instance] differential differentialAlgebra inclusionDifferentialAlgebra
attribute [local instance] constantAlgebra constantTower constantInclusionTower
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

local instance irreducibilityDescentLaurentDifferential : Differential L :=
  ⟨CompanionJets.laurentD⟩
local instance irreducibilityDescentLogDifferential : Differential E :=
  ⟨QuarticJet.Frobenius.logDerivative⟩
local instance irreducibilityDescentLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

private def descentData : GaloisIrreducibilityDescent.Data K ℂ Extension (Fin 4) Automorphism where
  connection := FifthComplex.connection
  u := basisFunctional
  horizontal := fun i v => basisFunctional_solution i v
  constants := fun c => (constants _).mpr ⟨c,rfl⟩
  det_ne_zero := by
    have h := fundamentalMatrix_determinant_ne_zero
    unfold fundamentalMatrix at h
    exact h
  automorphism := fun σ => σ.val
  fixes_constants := automorphism_constant
  actionMatrix := actionMatrix
  action := action_formula
  action_inverse := actionMatrix_mul_inverse

/-- The common fixed-field statement implies irreducibility of the
actual constant-matrix representation. The proof uses the unconditional
simplicity of the actual fifth-power module over ℂ(z). -/
theorem irreducible_of_fixed_field
    (hfixed : ∀ x : Extension, (∀ σ : Automorphism, σ.val x = x) →
      ∃ a : K, algebraMap K Extension a = x)
    (S : Submodule ℂ (Fin 4 → ℂ))
    (hS : ∀ σ : Automorphism, ∀ c ∈ S, (actionMatrix σ).mulVec c ∈ S) :
    S = ⊥ ∨ S = ⊤ :=
  descentData.irreducible_of_fixed_field FifthComplex.simple.2 hfixed S hS

end
end BinomialPowerSums.FifthSolutionField
