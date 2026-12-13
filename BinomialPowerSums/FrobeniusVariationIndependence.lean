import BinomialPowerSums.FifthFrobeniusBlock
import BinomialPowerSums.HigherLogConstants

/-! # Independent horizontal solutions from the formal variation chains

A vector at the top of a nilpotent chain gives an independent family of
its successive images. Applied to the actual quartic and fifth-power
logarithmic solutions, this produces three and four independent scalar
solutions over the complex constants. We also construct horizontal
functionals on the corresponding minimal scalar modules, whose values
at the identity class are exactly those successive variations.

This asserts independence over constants. It does not assert global
irreducibility or identify a global differential Galois group.
-/

namespace BinomialPowerSums.FrobeniusVariations
open PeriodSubquotient DifferentialBound RelativePeriodAlgebra HarmonicPeriods
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 6000

/-- Independence of every vector in a finite nilpotent chain. Only the
given vector, rather than the entire endomorphism, must be nilpotent. -/
theorem nilpotent_chain_independent {C V : Type*} [Field C] [AddCommGroup V]
    [Module C V] (T : V →ₗ[C] V) (q : ℕ) (v : V)
    (hz : (T^(q+1)) v = 0) (hn : (T^q) v ≠ 0) :
    LinearIndependent C (fun i : Fin (q+1) => (T^i.val) v) := by
  induction q generalizing v with
  | zero =>
    let _ : Unique (Fin (0+1)) := { default := 0, uniq := fun i => Fin.ext (by omega) }
    rw [linearIndependent_unique_iff]
    simpa using hn
  | succ q ih =>
    apply linearIndependent_finSucc.mpr
    constructor
    · have hz' : (T^(q+1)) (T v) = 0 := by
        rw [← Module.End.mul_apply,← pow_succ]
        exact hz
      have hn' : (T^q) (T v) ≠ 0 := by
        rw [← Module.End.mul_apply,← pow_succ]
        exact hn
      have h := ih (T v) hz' hn'
      change LinearIndependent C (fun i : Fin (q+1) => (T^(i.val+1)) v)
      simpa only [pow_succ,Module.End.mul_apply] using h
    · intro hv
      have hspan : Submodule.span C
          (Set.range (Fin.tail (fun i : Fin (q+1+1) => (T^i.val) v))) ≤
            (T^(q+1)).ker := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i,rfl⟩
        change (T^(q+1)) ((T^(i.val+1)) v) = 0
        rw [← Module.End.mul_apply,← pow_add]
        exact Module.End.pow_map_zero_of_le (by omega) hz
      exact hn (hspan hv)

local notation "QK" => RatFunc ℚ
local notation "L" => QuarticJet.L
local notation "LF" => QuarticJet.Frobenius.LogField
local notation "σ" => QuarticJet.Frobenius.monodromy
local notation "Dlog" => QuarticJet.Frobenius.logDerivative

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : Differential LF := ⟨Dlog⟩
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra

local instance : DifferentialAlgebra QK LF where
  deriv_algebraMap a := by
    change Dlog (QuarticJet.Frobenius.coefficient (QuarticJet.Frobenius.baseMap a)) =
      QuarticJet.Frobenius.coefficient
        (QuarticJet.Frobenius.baseMap (rationalParameter.deriv a))
    rw [QuarticJet.Frobenius.logDerivative,FormalLog.derivative_coefficient]
    exact congrArg QuarticJet.Frobenius.coefficient
      (QuarticJet.Frobenius.baseMap_derivative a)

/-- The variation is linear over the complex constant field. -/
def variationLinear : LF →ₗ[ℂ] LF :=
  ((FormalLog.turn L).restrictScalars ℂ).toLinearMap - LinearMap.id

theorem variationLinear_coe : (variationLinear : LF → LF) = variation σ := rfl

theorem variation_independent (q : ℕ) (y : LF)
    (hz : (variation σ)^[q+1] y = 0) (hn : (variation σ)^[q] y ≠ 0) :
    LinearIndependent ℂ (fun i : Fin (q+1) => (variation σ)^[i.val] y) := by
  have h := nilpotent_chain_independent variationLinear q y
    (by simpa only [Module.End.pow_apply,variationLinear_coe] using hz)
    (by simpa only [Module.End.pow_apply,variationLinear_coe] using hn)
  simpa only [Module.End.pow_apply,variationLinear_coe] using h

section Functionals
variable {V : Type*} [AddCommGroup V] [Module QK V]

/-- Apply the formal turn to a horizontal functional and subtract it. -/
def variationFunctional (f : V →ₗ[QK] LF) : V →ₗ[QK] LF :=
  (σ).toLinearMap.comp f - f

theorem variationFunctional_apply (f : V →ₗ[QK] LF) (x : V) :
    variationFunctional f x = variation σ (f x) := rfl

theorem variationFunctional_iterate (n : ℕ) (f : V →ₗ[QK] LF) (x : V) :
    ((variationFunctional^[n]) f) x = (variation σ)^[n] (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      variationFunctional_apply,ih]

theorem variationFunctional_isSolution {D : Connection QK V} {f : V →ₗ[QK] LF}
    (hf : D.IsSolution f) : D.IsSolution (variationFunctional f) := by
  intro x
  change Dlog (σ (f x) - f x) = σ (f (D.deriv x)) - f (D.deriv x)
  rw [map_sub,QuarticJet.Frobenius.monodromy_differential]
  change σ ((f x)′) - (f x)′ = _
  rw [hf x]

theorem variationFunctional_iterate_isSolution {D : Connection QK V}
    {f : V →ₗ[QK] LF} (hf : D.IsSolution f) (n : ℕ) :
    D.IsSolution ((variationFunctional^[n]) f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact variationFunctional_isSolution ih

def evaluateAt (x : V) : (V → LF) →ₗ[ℂ] LF where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Functionals

abbrev ScalarModule (M : ℕ →₀ QK) :=
  (ℕ →₀ QK) ⧸ (differentialRightProduct M).range

theorem scalar_derivative_monomial (M : ℕ →₀ QK) (n : ℕ) :
    (scalarOperatorConnection M).deriv
        (Submodule.Quotient.mk (Finsupp.single n (1 : QK))) =
      Submodule.Quotient.mk (Finsupp.single (n+1) (1 : QK)) := by
  have h : operatorConnection.deriv (Finsupp.single n (1 : QK)) =
      Finsupp.single (n+1) (1 : QK) := by
    change (Finsupp.liftAddHom _) (Finsupp.single n (1 : QK)) = _
    simp only [Finsupp.liftAddHom_apply_single,AddMonoidHom.add_apply,
      AddMonoidHom.comp_apply,Finsupp.singleAddHom_apply]
    change Finsupp.single n (rationalParameter.deriv 1) + Finsupp.single (n+1) 1 = _
    rw [rationalParameter.deriv.map_one_eq_zero,Finsupp.single_zero,zero_add]
  change (differentialRightProduct M).range.mkQ
    (operatorConnection.deriv (Finsupp.single n (1 : QK))) = _
  rw [h]
  rfl

/-- Every derivative row of a horizontal functional is fixed by its
value on the identity class. -/
theorem solution_monomial {M : ℕ →₀ QK} {f : ScalarModule M →ₗ[QK] LF}
    (hf : (scalarOperatorConnection M).IsSolution f) (n : ℕ) :
    f (Submodule.Quotient.mk (Finsupp.single n (1 : QK))) =
      (Dlog^[n]) (f (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK)))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← scalar_derivative_monomial M n]
    calc
      f ((scalarOperatorConnection M).deriv
          (Submodule.Quotient.mk (Finsupp.single n (1 : QK)))) =
          Dlog (f (Submodule.Quotient.mk (Finsupp.single n (1 : QK)))) := (hf _).symm
      _ = _ := by rw [ih,Function.iterate_succ_apply']

/-- A horizontal functional on a cyclic scalar module is uniquely
determined by its value on the identity class. -/
theorem solution_ext {M : ℕ →₀ QK} {f g : ScalarModule M →ₗ[QK] LF}
    (hf : (scalarOperatorConnection M).IsSolution f)
    (hg : (scalarOperatorConnection M).IsSolution g)
    (h : f (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) =
      g (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK)))) : f = g := by
  let S := (differentialRightProduct M).range
  have he : f.comp S.mkQ = g.comp S.mkQ := by
    apply Finsupp.lhom_ext
    intro n a
    rw [show Finsupp.single n a = a • Finsupp.single n (1 : QK) by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one],LinearMap.map_smul,LinearMap.map_smul]
    congr 1
    change f (Submodule.Quotient.mk (Finsupp.single n (1 : QK))) =
      g (Submodule.Quotient.mk (Finsupp.single n (1 : QK)))
    rw [solution_monomial hf,solution_monomial hg,h]
  apply LinearMap.ext
  intro x
  obtain ⟨P,rfl⟩ := S.mkQ_surjective x
  exact LinearMap.congr_fun he P

/-- An actual scalar solution with a full variation chain yields
independent horizontal functionals with exactly those scalar values. -/
theorem scalar_independent_solutions (M : ℕ →₀ QK) (q : ℕ) (y : LF)
    (hy : Finsupp.linearCombination QK (fun n => (Dlog^[n]) y) M = 0)
    (hz : (variation σ)^[q+1] y = 0) (hn : (variation σ)^[q] y ≠ 0) :
    ∃ u : Fin (q+1) → ScalarModule M →ₗ[QK] LF,
      (∀ i, (scalarOperatorConnection M).IsSolution (u i)) ∧
      LinearIndependent ℂ (fun i => (u i : ScalarModule M → LF)) ∧
      ∀ i, u i (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) =
        (variation σ)^[i.val] y := by
  obtain ⟨f,hf,he⟩ := solution_on_scalarOperatorConnection (M := M) (x := y)
    (by change Finsupp.linearCombination QK (fun n => (Dlog^[n]) y) M = 0; exact hy)
  refine ⟨fun i => (variationFunctional^[i.val]) f,
    fun i => variationFunctional_iterate_isSolution hf i.val,?_,?_⟩
  · apply LinearIndependent.of_comp
      (evaluateAt (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))))
    change LinearIndependent ℂ (fun i : Fin (q+1) =>
      ((variationFunctional^[i.val]) f) (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))))
    simpa only [variationFunctional_iterate,he] using variation_independent q y hz hn
  · intro i
    rw [variationFunctional_iterate,he]

theorem quartic_independent_solutions :
    ∃ u : Fin 3 → ScalarModule
        (differentialCoefficients QuarticJet.Frobenius.rationalOperator) →ₗ[QK] LF,
      (∀ i, (scalarOperatorConnection
        (differentialCoefficients QuarticJet.Frobenius.rationalOperator)).IsSolution (u i)) ∧
      LinearIndependent ℂ (fun i => (u i : ScalarModule
        (differentialCoefficients QuarticJet.Frobenius.rationalOperator) → LF)) ∧
      ∀ i, u i (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) =
        (variation σ)^[i.val] QuarticJet.Frobenius.logarithmicSolution := by
  apply scalar_independent_solutions _ 2 _ _
    QuarticJet.Frobenius.third_variation QuarticJet.Frobenius.second_variation_ne_zero
  simpa [differentialCoefficients,Algebra.smul_def] using
    (QuarticJet.Frobenius.rationalOperator_action QuarticJet.Frobenius.logarithmicSolution).trans
      QuarticJet.Frobenius.logarithmicSolution_equation

theorem fifth_independent_solutions :
    ∃ u : Fin 4 → ScalarModule (differentialCoefficients FifthFrobenius.rationalOperator) →ₗ[QK] LF,
      (∀ i, (scalarOperatorConnection
        (differentialCoefficients FifthFrobenius.rationalOperator)).IsSolution (u i)) ∧
      LinearIndependent ℂ (fun i => (u i : ScalarModule
        (differentialCoefficients FifthFrobenius.rationalOperator) → LF)) ∧
      ∀ i, u i (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) =
        (variation σ)^[i.val] FifthFrobenius.logarithmicSolution := by
  apply scalar_independent_solutions _ 3 _ _
    FifthFrobenius.fourth_variation FifthFrobenius.third_variation_ne_zero
  simpa [differentialCoefficients,Algebra.smul_def] using
    FifthFrobenius.logarithmicSolution_equation

end
end BinomialPowerSums.FrobeniusVariations
