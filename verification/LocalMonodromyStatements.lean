import BinomialPowerSums.LocalMonodromyExact
import BinomialPowerSums.LogarithmicMonodromyBound

/-!
# Independent statement contracts for the constructed local field

The statements below write the fields, actual connections, ramification
quantifiers, and exact numerical thresholds explicitly. They certify the
algebraic local construction and degree-zero geometry. They make no claim
about a positive-degree geometric monodromy theorem.
-/

namespace BinomialPowerSums.Verification.LocalMonodromyStatements

open PeriodSubquotient DifferentialAlgebraic FormalLocalClosure ParameterCotangent
open AlgebraicGeometry CategoryTheory RelativePeriodAlgebra
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] closureDifferential closureDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

local notation "K" => RatFunc ℚ
local notation "L" => QuarticJet.L
local notation "F" => QuarticJet.Frobenius.LogField
local notation "Ω" => AlgebraicClosure F

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : Differential F := ⟨QuarticJet.Frobenius.logDerivative⟩

/-- The common overfield is an actual algebraic closure, with no
algebraic-closedness hypothesis supplied by the caller. -/
theorem common_field_is_algebraically_closed : IsAlgClosed Ω := inferInstance

/-- The extended derivation has exactly the already identified complex
constants, with both inclusions in the statement. -/
theorem exact_complex_constants (x : Ω) :
    x′ = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ Ω c := FormalLocalClosure.constants_iff x

theorem turn_is_differential (x : Ω) :
    (FormalLocalClosure.monodromy x)′ = FormalLocalClosure.monodromy x′ :=
  FormalLocalClosure.monodromy_differential x

theorem turn_lifts_actual_translation (x : F) :
    FormalLocalClosure.monodromy (algebraMap F Ω x) =
      algebraMap F Ω (QuarticJet.Frobenius.monodromy x) :=
  FormalLocalClosure.monodromy_compatible x

theorem turn_fixes_all_constants (x : Ω) (hx : x′ = 0) :
    FormalLocalClosure.monodromy x = x :=
  FormalLocalClosure.monodromy_fixes_constants x hx

theorem both_actual_systems_are_full :
    QuarticFrobenius.connection.FullSolutions Ω ∧
      FifthFrobenius.Full.connection.FullSolutions Ω :=
  ⟨FormalLocalClosure.quartic_full_solutions,FormalLocalClosure.fifth_full_solutions⟩

/-- Every positive ramification still requires at least three variations
for the actual quartic module; three suffice for all solutions. -/
theorem quartic_exact_threshold (b : ℕ) :
    (∃ m : ℕ, 0 < m ∧ ∀ f : QuarticFrobenius.Module →ₗ[K] Ω,
      QuarticFrobenius.connection.IsSolution f → ∀ x,
      (variation (FormalLocalClosure.monodromy^m))^[b] (f x) = 0) ↔ 3 ≤ b :=
  FormalLocalClosure.quartic_bound_iff b

/-- The corresponding exact threshold for the actual fifth-power module
in precisely the same field and with precisely the same turn is four. -/
theorem fifth_exact_threshold (b : ℕ) :
    (∃ m : ℕ, 0 < m ∧ ∀ f : FifthFrobenius.Full.Module →ₗ[K] Ω,
      FifthFrobenius.Full.connection.IsSolution f → ∀ x,
      (variation (FormalLocalClosure.monodromy^m))^[b] (f x) = 0) ↔ 4 ≤ b :=
  FormalLocalClosure.fifth_bound_iff b

/-- The geometric result here concerns degree zero on every smooth
quasi-compact scheme over the original rational parameter field. -/
theorem smooth_degree_zero {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] [QuasiCompact p] :
    (gaussManinConnection p 0).FullSolutions Ω ∧
      (gaussManinConnection p 0).MonodromyBound FormalLocalClosure.monodromy 1 :=
  FormalLocalClosure.degree_zero_monodromy p

end
end BinomialPowerSums.Verification.LocalMonodromyStatements
