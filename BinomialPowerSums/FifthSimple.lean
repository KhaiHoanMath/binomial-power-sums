import BinomialPowerSums.FifthSeedFunctional
import BinomialPowerSums.FifthCommonTop
import BinomialPowerSums.FrobeniusSimplicity

/-! # Simplicity of the actual fifth-power minimal differential module

The full solution system, its exact constant field, its common top
variation, and injective evaluation on the actual seed are all proved.
They imply simplicity over ℚ(z), with no assumed irreducibility theorem
or Fuchs-relation bridge. Algebraic independence of the four seed
 derivatives and the global differential Galois group remain separate.
-/
namespace BinomialPowerSums.FifthFrobenius
open PeriodSubquotient DifferentialBound RelativePeriodAlgebra
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false

local notation "K" => RatFunc ℚ
local notation "L" => QuarticJet.L
local notation "E" => QuarticJet.Frobenius.LogField
local notation "σ" => QuarticJet.Frobenius.monodromy
local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
local instance : Nontrivial Full.Module :=
  Module.nontrivial_of_finrank_pos (R := K) (by rw [Full.module_finrank]; decide)

theorem top_functional_injective : Function.Injective (Full.basisFunctionals 3) := by
  apply SeedFunctional.injective_of_seed_value (Full.basisFunctionals_solution 3)
  rw [Full.basisFunctionals_value]
  change (variation σ)^[3] logarithmicSolution = 6*embedQ FifthLocal.fifthSeries
  rw [third_variation]
  rfl

/-- The actual rank-four minimal differential module of the ordinary
fifth-power seed is simple over the original rational parameter field. -/
theorem fifth_simple : Full.connection.Simple := by
  apply Full.full_solutions.simple_of_top_variation σ (Full.basisFunctionals 3)
    top_functional_injective
  intro f hf hne
  obtain ⟨n,c,_,hc,he⟩ := Full.common_top f hf hne
  exact ⟨n,c,hc,he⟩

/-- A concrete package of the simplicity, exact rank, full local
solution system, and maximal formal local block. -/
theorem fifth_simple_full_block :
    Full.connection.Simple ∧ Module.finrank K Full.Module = 4 ∧
    Full.connection.FullSolutions E ∧ Full.connection.HasLongBlock σ 3 :=
  ⟨fifth_simple,Full.module_finrank,Full.full_solutions,fifth_long_block⟩

end
end BinomialPowerSums.FifthFrobenius
