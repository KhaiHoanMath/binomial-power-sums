import BinomialPowerSums.DifferentialAlgebraicAutomorphism
import BinomialPowerSums.FullSolutionsBaseChange
import BinomialPowerSums.QuarticSimple
import BinomialPowerSums.MiddleDescentMonodromy

/-!
# One algebraically closed local field for the actual quartic and fifth-power blocks

We construct an algebraic closure of the complex Laurent-logarithm field,
its unique extended derivation, and a lift of logarithm translation. The
constant field remains exactly the complex numbers. Both actual minimal
modules have full solutions in this same field and retain their maximal
local blocks. All smooth degree-zero Gauss--Manin connections have full
solutions here and satisfy the finite-monodromy bound.

This resolves an algebraic local-field existence step. The positive-degree
geometric monodromy theorem and its compatibility with this formal turn
are separate assertions, not premises hidden in this construction.
-/

namespace BinomialPowerSums.FormalLocalClosure

open PeriodSubquotient DifferentialAlgebraic ParameterCotangent
open AlgebraicGeometry CategoryTheory RelativePeriodAlgebra
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] closureDifferential closureDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

local notation "K" => RatFunc ℚ
local notation "L" => QuarticJet.L
local notation "F" => QuarticJet.Frobenius.LogField

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : Differential F := ⟨QuarticJet.Frobenius.logDerivative⟩

local instance : IsScalarTower K L F :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

local instance : DifferentialAlgebra K F where
  deriv_algebraMap a := by
    change QuarticJet.Frobenius.logDerivative
      (QuarticJet.Frobenius.coefficient (QuarticJet.Frobenius.baseMap a)) = _
    rw [QuarticJet.Frobenius.logDerivative,FormalLog.derivative_coefficient]
    exact congrArg QuarticJet.Frobenius.coefficient
      (QuarticJet.Frobenius.baseMap_derivative a)

/-- A concrete algebraically closed overfield of the original formal
Laurent-logarithm field. -/
abbrev Field := AlgebraicClosure F

local instance : DifferentialAlgebra K Field where
  deriv_algebraMap a := by
    rw [IsScalarTower.algebraMap_apply K F Field,deriv_algebraMap,
      deriv_algebraMap]
    exact (IsScalarTower.algebraMap_apply K F Field _).symm

/-- The actual formal solution field embeds over the original rational
parameter field. -/
def inclusion : F →ₐ[K] Field := IsScalarTower.toAlgHom K F Field

theorem inclusion_differential (x : F) : (inclusion x)′ = inclusion x′ :=
  deriv_algebraMap x

/-- A lift of the actual formal logarithm translation. -/
def monodromy : Field ≃ₐ[K] Field :=
  closureAutomorphism QuarticJet.Frobenius.monodromy

theorem monodromy_compatible (x : F) :
    monodromy (inclusion x) = inclusion (QuarticJet.Frobenius.monodromy x) :=
  closureAutomorphism_algebraMap _ _

/-- The lifted turn fixes the original Laurent coefficient field. -/
theorem monodromy_coefficient (a : L) :
    monodromy (algebraMap L Field a) = algebraMap L Field a := by
  rw [IsScalarTower.algebraMap_apply L F Field]
  exact (closureAutomorphism_algebraMap _ _).trans
    (congrArg (algebraMap F Field) (QuarticJet.Frobenius.monodromy_coefficient a))

/-- The same lifted turn as an automorphism over the Laurent coefficient
field, allowing finite ramification of algebraic Laurent coefficients. -/
def coefficientMonodromy : Field ≃ₐ[L] Field :=
  { monodromy.toRingEquiv with commutes' := monodromy_coefficient }

theorem coefficientMonodromy_restrict : coefficientMonodromy.restrictScalars K = monodromy := by
  ext x
  rfl

def logarithm : Field := inclusion QuarticJet.Frobenius.logarithm

theorem monodromy_logarithm : monodromy logarithm = logarithm+1 := by
  rw [logarithm,monodromy_compatible,QuarticJet.Frobenius.monodromy_logarithm,map_add,map_one]

theorem monodromy_differential (x : Field) :
    (monodromy x)′ = monodromy x′ :=
  closureAutomorphism_differential _ QuarticJet.Frobenius.monodromy_differential x

/-- The constructed field has no differential constants beyond `ℂ`. -/
theorem constants (x : Field) (hx : x′ = 0) :
    ∃ c : ℂ, x = algebraMap ℂ Field c :=
  closure_constants (fun a ha => FormalLog.Constants.logarithm_constants a ha) x hx

theorem monodromy_fixes_constants (x : Field) (hx : x′ = 0) : monodromy x = x := by
  apply closureAutomorphism_fixes_constants
    (fun a ha => FormalLog.Constants.logarithm_constants a ha) _ _ x hx
  intro c
  rw [IsScalarTower.algebraMap_apply ℂ L F]
  exact QuarticJet.Frobenius.monodromy_coefficient _

local instance : FiniteDimensional K QuarticFrobenius.Module :=
  FiniteDimensional.of_finrank_pos (by rw [QuarticFrobenius.module_finrank]; decide)

local instance : FiniteDimensional K FifthFrobenius.Full.Module :=
  FiniteDimensional.of_finrank_pos (by rw [FifthFrobenius.Full.module_finrank]; decide)

theorem quartic_full_solutions : QuarticFrobenius.connection.FullSolutions Field :=
  QuarticFrobenius.full_solutions.map inclusion inclusion_differential

theorem fifth_full_solutions : FifthFrobenius.Full.connection.FullSolutions Field :=
  FifthFrobenius.Full.full_solutions.map inclusion inclusion_differential

/-- The actual quartic block has length three in the constructed common field. -/
theorem quartic_long_block : QuarticFrobenius.connection.HasLongBlock monodromy 2 :=
  QuarticJet.Frobenius.quartic_long_block.map inclusion inclusion_differential
    (fun x => (monodromy_compatible x).symm)

/-- The actual fifth-power block has length four in the same field. -/
theorem fifth_long_block : FifthFrobenius.Full.connection.HasLongBlock monodromy 3 :=
  FifthFrobenius.fifth_long_block.map inclusion inclusion_differential
    (fun x => (monodromy_compatible x).symm)

/-- Every smooth degree-zero Gauss--Manin connection has a full solution
system and finite monodromy in the same constructed field. -/
theorem degree_zero_monodromy {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] [QuasiCompact p] :
    (gaussManinConnection p 0).FullSolutions Field ∧
      (gaussManinConnection p 0).MonodromyBound monodromy 1 :=
  MiddleDescent.degree_zero_monodromy monodromy monodromy_fixes_constants p

theorem open_monodromy_below_one : OpenMonodromyBelow monodromy 1 :=
  MiddleDescent.open_monodromy_below_one monodromy monodromy_fixes_constants

end
end BinomialPowerSums.FormalLocalClosure
