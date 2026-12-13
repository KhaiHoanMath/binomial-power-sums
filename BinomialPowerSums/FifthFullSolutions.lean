import BinomialPowerSums.FifthFundamentalMatrix
import BinomialPowerSums.FrobeniusVariationIndependence
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# A full solution system for the minimal fifth-power module

The actual logarithmic variation chain has a nonsingular Wronskian and
therefore spans the scalar-valued dual of the rank-four minimal module.
This discharges the `FullSolutions` hypothesis for this concrete local
differential field.
-/

namespace BinomialPowerSums.FifthFrobenius.Full

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FrobeniusVariations
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false

local notation "K" => RatFunc ℚ
local notation "L" => QuarticJet.L
local notation "E" => QuarticJet.Frobenius.LogField
local notation "Dlog" => QuarticJet.Frobenius.logDerivative

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨Dlog⟩
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra

abbrev Module := ScalarModule (differentialCoefficients rationalOperator)
abbrev connection := scalarOperatorConnection (differentialCoefficients rationalOperator)

theorem module_finrank : _root_.Module.finrank K Module = 4 :=
  fifth_minimal_with_long_block.2.2.2.1

local instance : FiniteDimensional K Module :=
  FiniteDimensional.of_finrank_pos (by rw [module_finrank]; decide)

def initialEvaluation : (Module →ₗ[K] E) →ₗ[E] (Fin 4 → E) where
  toFun f i := f (Submodule.Quotient.mk (Finsupp.single i.val (1 : K)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The four horizontal functionals supplied by the variation chain
are a basis over the solution field of the full scalar-valued dual. -/
theorem fundamental_functionals :
    ∃ u : Fin 4 → Module →ₗ[K] E,
      (∀ i, connection.IsSolution (u i)) ∧
      LinearIndependent E u ∧ Submodule.span E (Set.range u) = ⊤ ∧
      ∀ i, u i (Submodule.Quotient.mk (Finsupp.single 0 (1 : K))) =
        (variation QuarticJet.Frobenius.monodromy)^[i.val] logarithmicSolution := by
  obtain ⟨u,hu,_,he⟩ := fifth_independent_solutions
  have hi : LinearIndependent E u := by
    apply LinearIndependent.of_comp initialEvaluation
    change LinearIndependent E (fun j => initialEvaluation (u j))
    have hcols : (fun j => initialEvaluation (u j)) = Fundamental.ordinaryMatrix.col := by
      funext j i
      change u j (Submodule.Quotient.mk (Finsupp.single i.val (1 : K))) = _
      rw [solution_monomial (hu j),he]
      rfl
    rw [hcols]
    exact Fundamental.independent_ordinary_columns
  refine ⟨u,hu,hi,hi.span_eq_top_of_card_eq_finrank ?_,he⟩
  rw [_root_.Module.finrank_linearMap_self,module_finrank]
  rfl

def basisFunctionals : Fin 4 → Module →ₗ[K] E :=
  Classical.choose fundamental_functionals

theorem basisFunctionals_solution (i : Fin 4) : connection.IsSolution (basisFunctionals i) :=
  (Classical.choose_spec fundamental_functionals).1 i

theorem basisFunctionals_independent : LinearIndependent E basisFunctionals :=
  (Classical.choose_spec fundamental_functionals).2.1

theorem basisFunctionals_span : Submodule.span E (Set.range basisFunctionals) = ⊤ :=
  (Classical.choose_spec fundamental_functionals).2.2.1

theorem basisFunctionals_value (i : Fin 4) :
    basisFunctionals i (Submodule.Quotient.mk (Finsupp.single 0 (1 : K))) =
      (variation QuarticJet.Frobenius.monodromy)^[i.val] logarithmicSolution :=
  (Classical.choose_spec fundamental_functionals).2.2.2 i

/-- Every horizontal functional has constant, complex coordinates in
the actual logarithmic variation basis. -/
theorem constant_expansion (f : Module →ₗ[K] E) (hf : connection.IsSolution f) :
    ∃ a : Fin 4 → ℂ, ∀ x, f x =
      ∑ i, algebraMap ℂ E (a i) * basisFunctionals i x := by
  have hm : f ∈ Submodule.span E (Set.range basisFunctionals) := by
    rw [basisFunctionals_span]
    exact Submodule.mem_top
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hm
  have hconst := Connection.constants_of_solution_sum Finset.univ a basisFunctionals
    basisFunctionals_solution basisFunctionals_independent (by rw [ha]; exact hf)
  have hc (i : Fin 4) : ∃ c : ℂ, a i = algebraMap ℂ E c :=
    FormalLog.Constants.logarithm_constants (a i) (hconst i (Finset.mem_univ i))
  choose c hc using hc
  refine ⟨c,fun x => ?_⟩
  have hx := congrArg (fun g : Module →ₗ[K] E => g x) ha
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hc] using hx.symm

/-- A full system of solutions of the actual rank-four fifth-power
module exists in the constructed formal logarithm field. -/
theorem full_solutions : connection.FullSolutions E := by
  obtain ⟨u,hu,_,hspan,_⟩ := fundamental_functionals
  have hle : Submodule.span E (Set.range u) ≤
      Submodule.span E {f | connection.IsSolution f} :=
    Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact hu i)
  rw [hspan] at hle
  intro f
  exact hle (Submodule.mem_top)

end
end BinomialPowerSums.FifthFrobenius.Full
