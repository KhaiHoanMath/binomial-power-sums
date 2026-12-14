import BinomialPowerSums.MonodromyBoundBaseChange
import BinomialPowerSums.QuarticSimple

/-!
# Exact upper local bounds for the quartic and fifth-power systems

The constructed logarithmic chains form full horizontal bases of the actual
minimal scalar modules. Their vanishing top variations therefore bound all
solutions, not just the displayed logarithmic solution.
-/

namespace BinomialPowerSums.FrobeniusMonodromyBounds

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FrobeniusVariations
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] RelativePeriodAlgebra.rationalParameter
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

local notation "K" => RatFunc ℚ
local notation "L" => QuarticJet.L
local notation "F" => QuarticJet.Frobenius.LogField
local notation "σ" => QuarticJet.Frobenius.monodromy
local notation "Dlog" => QuarticJet.Frobenius.logDerivative

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential F := ⟨Dlog⟩

private theorem fixes_constants (x : F) (hx : x′ = 0) : σ x = x := by
  obtain ⟨c,rfl⟩ := FormalLog.Constants.logarithm_constants x hx
  exact ((FormalLog.turn L).restrictScalars ℂ).commutes c

/-- A full scalar logarithmic chain provides the upper monodromy bound
on every solution of the scalar module. -/
theorem scalar_chain_bound (M : ℕ →₀ K) (q : ℕ) (y : F)
    (hy : Finsupp.linearCombination K (fun n => (Dlog^[n]) y) M = 0)
    (hz : (variation σ)^[q+1] y = 0) (hn : (variation σ)^[q] y ≠ 0)
    (hrank : Module.finrank K (ScalarModule M) = q+1) :
    (scalarOperatorConnection M).MonodromyBound σ (q+1) := by
  have : FiniteDimensional K (ScalarModule M) :=
    FiniteDimensional.of_finrank_pos (by rw [hrank]; omega)
  obtain ⟨u,hu,hi,he⟩ := scalar_independent_solutions M q y hy hz hn
  have hiF : LinearIndependent F u :=
    Connection.independent_over_solution_field (scalarOperatorConnection M)
      (fun a ha => FormalLog.Constants.logarithm_constants a ha) u hu hi
  have hspan : Submodule.span F (Set.range u) = ⊤ :=
    hiF.span_eq_top_of_card_eq_finrank (by
      rw [Module.finrank_linearMap_self,hrank]
      exact Fintype.card_fin (q+1))
  apply Connection.monodromyBound_of_solution_basis σ (q+1) u hu hiF hspan _ fixes_constants
  intro i x
  have hzero : (variationFunctional^[q+1]) (u i) = 0 := by
    apply solution_ext (variationFunctional_iterate_isSolution (hu i) (q+1))
      (by intro z; simp)
    rw [variationFunctional_iterate,he i,LinearMap.zero_apply,
      ← Function.iterate_add_apply,add_comm (q+1) i.val,Function.iterate_add_apply,hz]
    exact Function.iterate_fixed (variation_zero σ) i.val
  simpa only [variationFunctional_iterate,LinearMap.zero_apply] using
    LinearMap.congr_fun hzero x

/-- Every quartic solution is killed by the third local variation. -/
theorem quartic_bound : QuarticFrobenius.connection.MonodromyBound σ 3 := by
  apply scalar_chain_bound (differentialCoefficients QuarticJet.Frobenius.rationalOperator) 2
    QuarticJet.Frobenius.logarithmicSolution _ QuarticJet.Frobenius.third_variation
    QuarticJet.Frobenius.second_variation_ne_zero QuarticFrobenius.module_finrank
  simpa [differentialCoefficients,Algebra.smul_def] using
    (QuarticJet.Frobenius.rationalOperator_action QuarticJet.Frobenius.logarithmicSolution).trans
      QuarticJet.Frobenius.logarithmicSolution_equation

/-- Every fifth-power solution is killed by the fourth local variation. -/
theorem fifth_bound : FifthFrobenius.Full.connection.MonodromyBound σ 4 := by
  apply scalar_chain_bound (differentialCoefficients FifthFrobenius.rationalOperator) 3
    FifthFrobenius.logarithmicSolution _ FifthFrobenius.fourth_variation
    FifthFrobenius.third_variation_ne_zero FifthFrobenius.Full.module_finrank
  simpa [differentialCoefficients,Algebra.smul_def] using
    FifthFrobenius.logarithmicSolution_equation

end
end BinomialPowerSums.FrobeniusMonodromyBounds
