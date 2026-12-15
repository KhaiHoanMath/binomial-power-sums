import BinomialPowerSums.SeedPropagationSimple
import BinomialPowerSums.SeedSharpOrders
import BinomialPowerSums.SeedSharpReverse

/-!
# Simplicity of every rational seed differential module

For both signs and every exponent at least two the actual Laurent
derivative module and the quotient by any minimal differential equation
are simple over the original rational function field. The alternating
statement concerns the normalized seed, before quadratic substitution.
-/

namespace BinomialPowerSums.SeedPropagation

open SeedSharp SeedEulerTransfer SeedOrdinaryProductRankContinuation
  SeedAlternatingProductRankContinuation SeedRestoredTaylorContinuation
  HarmonicPeriods DifferentialBound DifferentialEquation RelativePeriodAlgebra

open scoped LaurentSeries RatFunc PowerSeries
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem ordinary_common (r : ℕ) (hr : 2 ≤ r) :
    CommonEquations (constantSeries (fun n => (ordinary r n : ℚ))) (restoredProductSpace r) := by
  rw [ordinary_input]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact ⟨fun P => ordinary_inclusion (by omega : 0 < s) P, fun P => ordinary_reverse hr P⟩

theorem alternating_common (r : ℕ) (hr : 2 ≤ r) :
    CommonEquations (evenInput (fun n => (alternating r n : ℚ)))
      (restoredAlternatingProductSpace r) := by
  rw [alternating_input]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact ⟨fun P => alternating_inclusion (by omega : 0 < s) P, fun P => alternating_reverse hr P⟩

/-- The actual ordinary Laurent derivative module is simple over ℚ(z). -/
theorem ordinary_simple (r : ℕ) (hr : 2 ≤ r) :
    (formalDerivativeConnection (primary r)).Simple := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  apply ordinary_simple_of_common (ordinary_common (s+1) hr)
    (restoredProductSpace_finrank s) (ordinary_least (s+1) hr)
  exact Nat.div_pos (by nlinarith) (by decide)

/-- The normalized alternating Laurent derivative module is simple over ℚ(z). -/
theorem alternating_simple (r : ℕ) (hr : 2 ≤ r) :
    (formalDerivativeConnection (signedPrimary r)).Simple := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  apply alternating_simple_of_common (alternating_common (s+1) hr)
    (restoredAlternatingProductSpace_finrank s) (alternating_least (s+1) hr)
  exact Nat.div_pos (by nlinarith) (by decide)

theorem ordinary_quotient_simple (r : ℕ) (hr : 2 ≤ r)
    (R : Fin ((r+1)^2/8+1) → RatFunc ℚ) (hR : RationalOperatorAnnihilates R (primary r))
    (hl : R (Fin.last _) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients R)).Simple :=
  minimal_operator_simple (ordinary_least r hr) (ordinary_simple r hr) hR hl

theorem alternating_quotient_simple (r : ℕ) (hr : 2 ≤ r)
    (R : Fin (r^2/4+1) → RatFunc ℚ) (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hl : R (Fin.last _) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients R)).Simple :=
  minimal_operator_simple (alternating_least r hr) (alternating_simple r hr) hR hl

end
end BinomialPowerSums.SeedPropagation
