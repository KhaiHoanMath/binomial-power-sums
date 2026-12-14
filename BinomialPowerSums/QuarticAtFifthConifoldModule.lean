import BinomialPowerSums.QuarticAtFifthConifold
import BinomialPowerSums.QuarticOrthogonalForm
import BinomialPowerSums.QuarticGaloisFixedField

/-!
# The quartic ordinary-point system solves the actual minimal module

The log-free system at `z=1/32` gives three horizontal functionals on
the certified quartic minimal module, and its invertible Wronskian proves
that they form a complete system.  Thus the fifth-power conifold
translation fixes a full quartic system, rather than only one solution.
-/

namespace BinomialPowerSums.QuarticAtFifthConifold

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FifthComplex FifthLocal
open scoped Differential PowerSeries RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
set_option backward.isDefEq.respectTransparency false

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential LocalField := ⟨ConifoldField.originalDerivative⟩

local instance : DifferentialAlgebra QK LocalField where
  deriv_algebraMap a := by
    rw [IsScalarTower.algebraMap_apply QK K LocalField a,
      deriv_algebraMap,deriv_algebraMap]
    exact (IsScalarTower.algebraMap_apply QK K LocalField a′).symm

private theorem parameter_map :
    algebraMap QK LocalField RatFunc.X = ConifoldField.embed parameterSeries := by
  change ConifoldField.coefficient (ConifoldModule.baseMap RatFunc.X) =
    ConifoldField.coefficient (PrimeJet.emb parameterSeries)
  have h := congrArg ConifoldField.coefficient
    (ConifoldModule.baseMap_polynomial (Polynomial.X : Polynomial ℚ))
  simpa only [RatFunc.algebraMap_X,Polynomial.map_X,Polynomial.X_comp,parameterSeries,
    Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_C,Polynomial.coe_X,
    Polynomial.coe_one] using h

theorem coefficients_embed (i : Fin 4) :
    ConifoldField.embed (coefficients i) =
      algebraMap QK LocalField (QuarticJet.Frobenius.rationalOperator i) := by
  rw [QuarticOrthogonal.operator_as_values]
  fin_cases i <;>
    simp [coefficients,QuarticOrthogonal.coefficients,parameter_map,map_add,map_sub,
      map_mul,map_pow,map_neg,map_ofNat]

def solution (j : Fin 3) : LocalField := fundamentalMatrix 0 j

theorem solution_jets (i j : Fin 3) :
    (Differential.deriv^[i.val]) (solution j) = fundamentalMatrix i j := by
  fin_cases i <;>
    simp [solution,Function.iterate_succ_apply',derivative_zero,derivative_one]

theorem solution_equation (j : Fin 3) :
    (∑ i : Fin 4, algebraMap QK LocalField (QuarticJet.Frobenius.rationalOperator i)*
      (Differential.deriv^[i.val]) (solution j)) = 0 := by
  simp only [← coefficients_embed,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
    Function.iterate_zero,Function.id_def,Fin.sum_univ_zero,add_zero]
  simpa [solution,Function.iterate_succ_apply',derivative_zero,derivative_one,
    add_assoc] using scalar_equation j

private theorem realization_functional (j : Fin 3) :
    ∃ f : QuarticFrobenius.Module →ₗ[QK] LocalField,
      QuarticFrobenius.connection.IsSolution f ∧
      f (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) = solution j := by
  apply solution_on_scalarOperatorConnection
  change Finsupp.linearCombination QK
    (fun n => (Differential.deriv^[n]) (solution j))
    (differentialCoefficients QuarticJet.Frobenius.rationalOperator) = 0
  simpa [differentialCoefficients,Algebra.smul_def] using solution_equation j

def rationalFunctional (j : Fin 3) : QuarticFrobenius.Module →ₗ[QK] LocalField :=
  Classical.choose (realization_functional j)

theorem rationalFunctional_solution (j : Fin 3) :
    QuarticFrobenius.connection.IsSolution (rationalFunctional j) :=
  (Classical.choose_spec (realization_functional j)).1

theorem rationalFunctional_value (j : Fin 3) :
    rationalFunctional j (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) = solution j :=
  (Classical.choose_spec (realization_functional j)).2

private theorem rationalFunctional_monomial (j : Fin 3) (n : ℕ) :
    rationalFunctional j (Submodule.Quotient.mk (Finsupp.single n (1 : QK))) =
      (Differential.deriv^[n]) (solution j) := by
  induction n with
  | zero => exact rationalFunctional_value j
  | succ n ih =>
    rw [← FrobeniusVariations.scalar_derivative_monomial _ n,
      ← rationalFunctional_solution j,ih,Function.iterate_succ_apply']

theorem rationalFunctional_basis (i j : Fin 3) :
    rationalFunctional j (QuarticComplex.rationalBasis i) = fundamentalMatrix i j := by
  rw [QuarticComplex.rationalBasis_monomial,rationalFunctional_monomial,solution_jets]

private def evaluateRationalBasis : (QuarticFrobenius.Module →ₗ[QK] LocalField) →ₗ[LocalField]
    (Fin 3 → LocalField) where
  toFun f i := f (QuarticComplex.rationalBasis i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rationalFunctional_independent : LinearIndependent LocalField rationalFunctional := by
  apply LinearIndependent.of_comp evaluateRationalBasis
  have he : evaluateRationalBasis ∘ rationalFunctional = fundamentalMatrix.col := by
    funext j i
    exact rationalFunctional_basis i j
  rw [he]
  exact Matrix.linearIndependent_cols_iff_isUnit.mpr fundamentalMatrix_isUnit

/-- A full horizontal system for the original complex quartic module. -/
def functional (j : Fin 3) : QuarticComplex.Module →ₗ[K] LocalField :=
  Connection.extendFunctional QuarticComplex.rationalBasis (rationalFunctional j)

theorem functional_solution (j : Fin 3) :
    QuarticComplex.connection.IsSolution (functional j) :=
  Connection.extend_solution QuarticFrobenius.connection QuarticComplex.rationalBasis
    (rationalFunctional_solution j)

theorem functional_independent : LinearIndependent LocalField functional :=
  Connection.independent_extended QuarticComplex.rationalBasis rationalFunctional
    rationalFunctional_independent

theorem functional_single (i j : Fin 3) :
    functional j (Pi.single i 1) = fundamentalMatrix i j := by
  rw [functional,Connection.extendFunctional_single,rationalFunctional_basis]

/-- The ordinary-point Wronskian satisfies precisely the same rational
system as the quartic origin Wronskian. -/
theorem fundamentalMatrix_equation :
    DifferentialMatrix.derivative fundamentalMatrix =
      QuarticSolutionField.systemMatrix.map (algebraMap K LocalField)*fundamentalMatrix := by
  funext i j
  change (fundamentalMatrix i j)′ = _
  rw [← functional_single,functional_solution j]
  have he (v : QuarticComplex.Module) : functional j v =
      ∑ k, algebraMap K LocalField (v k)*fundamentalMatrix k j := by
    conv_lhs => rw [← (Pi.basisFun K (Fin 3)).sum_repr v]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [(functional j).map_smul]
    simp only [Pi.basisFun_apply,Pi.basisFun_repr,Algebra.smul_def,functional_single]
  exact he (QuarticComplex.connection.deriv (Pi.single i 1))

theorem full_solutions : QuarticComplex.connection.FullSolutions LocalField :=
  Connection.full_extended QuarticFrobenius.connection QuarticComplex.rationalBasis
    rationalFunctional rationalFunctional_solution rationalFunctional_independent

theorem turn_functional (j : Fin 3) (v : QuarticComplex.Module) :
    ConifoldField.turn (functional j v) = functional j v := by
  rw [← (Pi.basisFun K (Fin 3)).sum_repr v,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(functional j).map_smul]
  simp only [Pi.basisFun_apply,Pi.basisFun_repr,Algebra.smul_def,functional_single,map_mul,
    turn_fundamentalMatrix]
  have hc (a : K) : ConifoldField.turn (algebraMap K LocalField a) =
      algebraMap K LocalField a :=
    FormalLog.turn_coefficient ConifoldField.Laurent (FifthConifoldComplex.baseMap a)
  rw [hc]

/-- Every quartic horizontal functional in this logarithm field is
fixed pointwise by the fifth-power conifold turn. -/
theorem every_solution_fixed (f : QuarticComplex.Module →ₗ[K] LocalField)
    (hf : QuarticComplex.connection.IsSolution f) (v : QuarticComplex.Module) :
    ConifoldField.turn (f v) = f v := by
  have hs : Submodule.span LocalField (Set.range functional) = ⊤ := by
    apply functional_independent.span_eq_top_of_card_eq_finrank
    rw [_root_.Module.finrank_linearMap_self,QuarticComplex.rank_three]
    rfl
  obtain ⟨a,ha⟩ := Connection.constant_coordinates QuarticComplex.connection functional
    functional_solution functional_independent hs FifthConifoldComplex.constants f hf
  rw [ha,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,turn_functional]
  have hc : ConifoldField.turn (algebraMap ℂ LocalField (a i)) =
      algebraMap ℂ LocalField (a i) := (ConifoldField.turn.restrictScalars ℂ).commutes (a i)
  rw [hc]

/-- The full quartic system is fixed by every automorphism that fixes
the Laurent coefficient field, including all complex logarithm translations. -/
theorem every_solution_fixed_of_coefficients (σ : LocalField ≃ₐ[K] LocalField)
    (hσ : ∀ a : ConifoldField.Laurent,
      σ (ConifoldField.coefficient a) = ConifoldField.coefficient a)
    (f : QuarticComplex.Module →ₗ[K] LocalField)
    (hf : QuarticComplex.connection.IsSolution f) (v : QuarticComplex.Module) :
    σ (f v) = f v := by
  have hb (j : Fin 3) (w : QuarticComplex.Module) : σ (functional j w) = functional j w := by
    rw [← (Pi.basisFun K (Fin 3)).sum_repr w,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(functional j).map_smul]
    simp only [Pi.basisFun_apply,Pi.basisFun_repr,Algebra.smul_def,functional_single,map_mul,
      σ.commutes]
    exact congrArg (algebraMap K LocalField (w i)*·) (hσ (PrimeJet.emb (formalMatrix i j)))
  have hs : Submodule.span LocalField (Set.range functional) = ⊤ := by
    apply functional_independent.span_eq_top_of_card_eq_finrank
    rw [_root_.Module.finrank_linearMap_self,QuarticComplex.rank_three]
    rfl
  obtain ⟨a,ha⟩ := Connection.constant_coordinates QuarticComplex.connection functional
    functional_solution functional_independent hs FifthConifoldComplex.constants f hf
  rw [ha,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,hb]
  congr 1
  exact (σ.restrictScalars ℂ).commutes (a i)

end
end BinomialPowerSums.QuarticAtFifthConifold
