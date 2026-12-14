import BinomialPowerSums.LocalMonodromyClosure
import BinomialPowerSums.LogarithmicMonodromyBound

/-!
# A bounded-expansion criterion in the actual common local field

This specializes the algebraic logarithmic bound to the constructed
algebraic closure of the original complex Laurent-logarithm field.
Only the solution expansions remain as input: algebraic closedness,
exact constants, the differential turn, and its logarithm translation
have already been constructed.
-/

namespace BinomialPowerSums.FormalLocalClosure

open PeriodSubquotient DifferentialAlgebraic
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] RelativePeriodAlgebra.rationalParameter
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] closureDifferential closureDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false

local notation "K" => RatFunc ℚ
local notation "L" => QuarticJet.L
local notation "F" => QuarticJet.Frobenius.LogField

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : Differential F := ⟨QuarticJet.Frobenius.logDerivative⟩

/-- In the explicitly constructed common local field, a full horizontal
basis with logarithmic degree at most `q` and algebraic Laurent
coefficients yields the bound `q+1` after a common positive ramification. -/
theorem bound_of_logarithmic_basis {V I J : Type*}
    [AddCommGroup V] [Module K V] [Fintype I] [Fintype J]
    (D : Connection K V) (u : I → V →ₗ[K] Field)
    (hu : ∀ i, D.IsSolution (u i)) (hi : LinearIndependent Field u)
    (hspan : Submodule.span Field (Set.range u) = ⊤)
    (b : Module.Basis J K V) (q : ℕ) (p : I → J → Polynomial Field)
    (he : ∀ i j, u i (b j) = (p i j).eval logarithm)
    (hd : ∀ i j, (p i j).natDegree ≤ q)
    (ha : ∀ i j n, IsAlgebraic L ((p i j).coeff n)) :
    D.MonodromyBound monodromy (q+1) := by
  apply LogarithmicMonodromy.bound_of_compatible_logarithmic_basis
    D coefficientMonodromy monodromy (fun _ => rfl) logarithm
    monodromy_logarithm constants _ u hu hi hspan b q p he hd ha
  intro c
  change monodromy (algebraMap ℂ Field c) = algebraMap ℂ Field c
  rw [IsScalarTower.algebraMap_apply ℂ L Field]
  exact monodromy_coefficient _

end
end BinomialPowerSums.FormalLocalClosure
