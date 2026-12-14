import BinomialPowerSums.LocalMonodromyClosure
import BinomialPowerSums.FrobeniusMonodromyBounds

/-!
# Exact local indices in the constructed algebraically closed solution field

The actual quartic and fifth-power scalar modules have local nilpotence
indices exactly three and four. The upper bounds are transported from
their full logarithmic solution systems; the lower bounds use the
already constructed nonzero terminal variations, including after every
positive ramification. No geometric positive-degree bound is assumed.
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

/-- Every embedded complex scalar remains a differential constant. -/
theorem complex_derivative (c : ℂ) : (algebraMap ℂ Field c)′ = 0 := by
  have hL : (algebraMap ℂ L c)′ = 0 := by
    rw [FormalLog.Constants.laurent_derivative]
    ext n
    simp [LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
  have hF : (algebraMap ℂ F c)′ = 0 := by
    rw [IsScalarTower.algebraMap_apply ℂ L F]
    change FormalLog.derivative L _ (algebraMap L F (algebraMap ℂ L c)) = 0
    rw [FormalLog.derivative_coefficient,hL,map_zero]
  rw [IsScalarTower.algebraMap_apply ℂ F Field,deriv_algebraMap,hF,map_zero]

/-- Exact equality of the differential constant field with the embedded
complex numbers, in both directions. -/
theorem constants_iff (x : Field) : x′ = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ Field c := by
  constructor
  · exact constants x
  · rintro ⟨c,rfl⟩
    exact complex_derivative c

local instance : FiniteDimensional K QuarticFrobenius.Module :=
  FiniteDimensional.of_finrank_pos (by rw [QuarticFrobenius.module_finrank]; decide)

local instance : FiniteDimensional K FifthFrobenius.Full.Module :=
  FiniteDimensional.of_finrank_pos (by rw [FifthFrobenius.Full.module_finrank]; decide)

/-- The third variation kills every quartic solution in the common closure. -/
theorem quartic_bound : QuarticFrobenius.connection.MonodromyBound monodromy 3 :=
  FrobeniusMonodromyBounds.quartic_bound.map QuarticFrobenius.full_solutions
    inclusion inclusion_differential (fun x => (monodromy_compatible x).symm)
    monodromy_fixes_constants

/-- The fourth variation kills every fifth-power solution in the same closure. -/
theorem fifth_bound : FifthFrobenius.Full.connection.MonodromyBound monodromy 4 :=
  FrobeniusMonodromyBounds.fifth_bound.map FifthFrobenius.Full.full_solutions
    inclusion inclusion_differential (fun x => (monodromy_compatible x).symm)
    monodromy_fixes_constants

/-- The exact local nilpotence threshold for the actual quartic module,
even when a further positive power of the turn is allowed. -/
theorem quartic_bound_iff (b : ℕ) :
    QuarticFrobenius.connection.MonodromyBound monodromy b ↔ 3 ≤ b := by
  constructor
  · intro hb
    by_contra hn
    exact quartic_long_block.not_bound (b := b) (by omega) hb
  · exact quartic_bound.mono

/-- The exact local nilpotence threshold for the actual fifth-power module,
with the same convention allowing arbitrary finite ramification. -/
theorem fifth_bound_iff (b : ℕ) :
    FifthFrobenius.Full.connection.MonodromyBound monodromy b ↔ 4 ≤ b := by
  constructor
  · intro hb
    by_contra hn
    exact fifth_long_block.not_bound (b := b) (by omega) hb
  · exact fifth_bound.mono

end
end BinomialPowerSums.FormalLocalClosure
