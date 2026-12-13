import BinomialPowerSums.FifthConifoldModule
import BinomialPowerSums.HigherHorizontalIndependence
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Completeness of the fifth-power conifold solution system

The constructed four-dimensional complex system is the entire horizontal
solution space in the formal logarithm field. Consequently its rank-one,
square-zero variation is the actual complete local action.
-/

namespace BinomialPowerSums.FifthLocal.ConifoldModule

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra ConifoldField
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra logBaseAlgebra
set_option backward.isDefEq.respectTransparency false

local notation "QK" => RatFunc ℚ
local instance : Differential Laurent := ⟨CompanionJets.laurentD⟩
local instance : CharZero Laurent :=
  charZero_of_injective_algebraMap (algebraMap ℂ Laurent).injective
local instance : Differential Field := ⟨originalDerivative⟩

theorem original_constants (a : Field) (ha : originalDerivative a = 0) :
    ∃ c : ℂ, a = algebraMap ℂ Field c := by
  have hh : localDerivative a = 0 := by
    change (32 : Field)*localDerivative a = 0 at ha
    exact (mul_eq_zero.mp ha).resolve_left (by norm_num)
  exact FormalLog.Constants.logarithm_constants a hh

def parameterBasis : _root_.Module.Basis (Fin 4) ℂ Parameters :=
  (Pi.basisFun ℂ (Fin 4)).map (solutionEquiv (K := ℂ))

def basisFunctionals (i : Fin 4) : ScalarModule →ₗ[QK] Field :=
  scalarFunctional (parameterBasis i)

theorem basisFunctionals_solution (i : Fin 4) : connection.IsSolution (basisFunctionals i) :=
  scalarFunctional_solution _

theorem basisFunctionals_independent : LinearIndependent Field basisFunctionals := by
  have hc : LinearIndependent ℂ (fun i : Fin 4 =>
      (basisFunctionals i : ScalarModule → Field)) :=
    parameterBasis.linearIndependent.map' functionals (LinearMap.ker_eq_bot.mpr functionals_injective)
  exact Connection.independent_over_solution_field connection original_constants
    basisFunctionals basisFunctionals_solution hc

theorem module_finrank : _root_.Module.finrank QK ScalarModule = 4 :=
  FifthFrobenius.fifth_minimal_with_long_block.2.2.2.1

local instance : FiniteDimensional QK ScalarModule :=
  FiniteDimensional.of_finrank_pos (by rw [module_finrank]; decide)

theorem basisFunctionals_span : Submodule.span Field (Set.range basisFunctionals) = ⊤ := by
  apply basisFunctionals_independent.span_eq_top_of_card_eq_finrank
  rw [_root_.Module.finrank_linearMap_self,module_finrank]
  rfl

/-- The conifold field contains a full system for the actual minimal
fifth-power scalar differential module. -/
theorem full_solutions : connection.FullSolutions Field := by
  have hle : Submodule.span Field (Set.range basisFunctionals) ≤
      Submodule.span Field {f | connection.IsSolution f} :=
    Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact basisFunctionals_solution i)
  rw [basisFunctionals_span] at hle
  intro f
  exact hle Submodule.mem_top

/-- Every horizontal functional belongs to the constructed complex
four-dimensional conifold system. -/
theorem every_solution_realized (f : ScalarModule →ₗ[QK] Field)
    (hf : connection.IsSolution f) : ∃ p : Parameters, ∀ x, f x = functionals p x := by
  have hm : f ∈ Submodule.span Field (Set.range basisFunctionals) := by
    rw [basisFunctionals_span]
    exact Submodule.mem_top
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun Field).mp hm
  have hconst := Connection.constants_of_solution_sum Finset.univ a basisFunctionals
    basisFunctionals_solution basisFunctionals_independent (by rw [ha]; exact hf)
  have hc (i : Fin 4) : ∃ c : ℂ, a i = algebraMap ℂ Field c :=
    original_constants (a i) (hconst i (Finset.mem_univ i))
  choose c hc using hc
  refine ⟨∑ i, c i • parameterBasis i,fun x => ?_⟩
  have hx := congrArg (fun g : ScalarModule →ₗ[QK] Field => g x) ha
  simp only [map_sum,map_smul]
  simp only [Finset.sum_apply,Pi.smul_apply]
  simp only [Algebra.smul_def]
  have he (i : Fin 4) : functionals (parameterBasis i) x = basisFunctionals i x := rfl
  simp_rw [he]
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hc] using hx.symm

theorem unique_solution_coordinates (f : ScalarModule →ₗ[QK] Field)
    (hf : connection.IsSolution f) : ∃! p : Parameters, ∀ x, f x = functionals p x := by
  obtain ⟨p,hp⟩ := every_solution_realized f hf
  refine ⟨p,hp,?_⟩
  intro q hq
  apply functionals_injective
  funext x
  exact (hq x).symm.trans (hp x)

/-- Every horizontal functional has its first variation in the same
nonzero one-dimensional line. -/
theorem every_variation_on_one_line (f : ScalarModule →ₗ[QK] Field)
    (hf : connection.IsSolution f) : ∃ c : ℂ, ∀ x,
      monodromy (f x)-f x = c • moduleVariation logarithmicPoint x := by
  obtain ⟨p,hp⟩ := every_solution_realized f hf
  refine ⟨p.val.2 1,fun x => ?_⟩
  rw [hp]
  exact congrFun (moduleVariation_formula p) x

/-- The square of the variation vanishes on every horizontal functional
in this complete local system. -/
theorem every_second_variation_zero (f : ScalarModule →ₗ[QK] Field)
    (hf : connection.IsSolution f) (x : ScalarModule) :
    monodromy (monodromy (f x)-f x)-(monodromy (f x)-f x) = 0 := by
  obtain ⟨p,hp⟩ := every_solution_realized f hf
  rw [hp]
  exact congrFun (moduleVariation_square_zero p) x

end
end BinomialPowerSums.FifthLocal.ConifoldModule
