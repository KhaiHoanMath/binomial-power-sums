import BinomialPowerSums.GeometricObstruction
import BinomialPowerSums.FifthFrobeniusBlock

/-! # Lower bounds for the zero-exponent blocks of ambient connections

The ordinary quartic and fifth-power minimal modules force multiplicities
at least three and four respectively in any normalized indicial bound
on any ambient connection. The two witnesses use the actual scalar
operators and their existing Frobenius series.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient
open DifferentialBound RelativePeriodAlgebra PrincipalAnnihilator Polynomial
open HarmonicPeriods DifferentialEquation
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra logBaseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

local notation "realization" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

private theorem realization_C (a : L) : realization (C a) = coefficient a :=
  RatFunc.algebraMap_C _

private theorem realization_X : realization X = logarithm := RatFunc.algebraMap_X

private theorem realization_scalar (a : QK) :
    realization (algebraMap QK L[X] a) = algebraMap QK LogField a := by
  rw [Polynomial.algebraMap_apply,realization_C]
  rfl

private theorem realization_derivative (p : L[X]) :
    realization (Differential.implicitDeriv (C x⁻¹) p) = logDerivative (realization p) :=
  (FormalLog.derivative_polynomial L x⁻¹ p).symm

/-- The coefficientwise logarithmic derivative defines a connection before
passing to the field of rational functions in the logarithm. -/
private def polynomialConnection : Connection QK L[X] where
  deriv := (Differential.implicitDeriv (C x⁻¹)).toAddMonoidHom
  leibniz a p := by
    change Differential.implicitDeriv (C x⁻¹) (a • p) =
      a′ • p + a • Differential.implicitDeriv (C x⁻¹) p
    have ha : (algebraMap QK L a)′ = algebraMap QK L a′ := baseMap_derivative a
    rw [Algebra.smul_def,Algebra.smul_def a′,Algebra.smul_def a,
      Polynomial.algebraMap_apply,Polynomial.algebraMap_apply,Derivation.leibniz,
      Differential.implicitDeriv_C,ha,smul_eq_mul,smul_eq_mul]
    ring

/-- A scalar logarithmic solution yields a polynomial-valued horizontal
functional on the entire operator module. -/
theorem scalar_log_solution {d : ℕ} {P : Fin (d+1) → QK} (p : L[X])
    (hp : ∑ i, algebraMap QK LogField (P i) *
      (logDerivative^[i.val]) (realization p) = 0) :
    ∃ f, LogSolution (scalarOperatorConnection (differentialCoefficients P)) f ∧
      f (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) = p := by
  let M := differentialCoefficients P
  let D := polynomialConnection
  let g := classJetMap D p
  have hg : operatorConnection.Horizontal D g := fun R => (classJetMap_deriv D p R).symm
  have hder (j : ℕ) : realization ((D.deriv^[j]) p) = (logDerivative^[j]) (realization p) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
      exact realization_derivative _
  have hz : g M = 0 := by
    apply RatFunc.algebraMap_injective L
    change realization (g M) = realization 0
    simpa only [g,M,classJetMap,differentialCoefficients,map_sum,
      Finsupp.linearCombination_single,Algebra.smul_def,map_mul,realization_scalar,
      hder,map_zero] using hp
  have hk : (differentialRightProduct M).range ≤ LinearMap.ker g := by
    change (classJetMap operatorConnection M).range ≤ _
    rw [classJetMap_range]
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    induction n with
    | zero => exact hz
    | succ n ih =>
      change (operatorConnection.deriv^[n+1]) M ∈ LinearMap.ker g
      rw [Function.iterate_succ_apply']
      exact hg.ker_stable _ ih
  refine ⟨(differentialRightProduct M).range.liftQ (M₂ := Polynomial L) (τ₁₂ := RingHom.id QK) g hk,?_,?_⟩
  · intro y
    obtain ⟨R,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact hg R
  · rw [Submodule.liftQ_apply]
    simp [g,classJetMap]

variable {V : Type} [AddCommGroup V] [Module QK V] {D : Connection QK V} {b : ℕ}

/-- Every ambient realization of the ordinary quartic minimal module
forces a block of size at least three at exponent zero. -/
theorem quartic_residue_lower_bound (h : ResidueBound D b)
    (hsub : (scalarOperatorConnection (differentialCoefficients
      QuarticJet.Frobenius.rationalOperator)).IsSubquotientOf D) : 3 ≤ b := by
  let p : L[X] := C (emb f₀) * X^2 + C (emb logarithmicOne) * X + C (emb logarithmicZero)
  have he : realization p = logarithmicSolution := by
    simp only [p,map_add,map_mul,map_pow,realization_C,realization_X]
    rfl
  obtain ⟨f,hf,hev⟩ := scalar_log_solution
    (P := QuarticJet.Frobenius.rationalOperator) p (by
      rw [he,rationalOperator_action,logarithmicSolution_equation])
  by_contra! hb
  have hz := (h.subquotient hsub).coeff_eq_zero hf
    (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) 2 (by omega)
  rw [hev] at hz
  have hp : p.coeff 2 = emb f₀ := by simp [p,Polynomial.coeff_X_pow]
  rw [hp,emb_f] at hz
  exact f_ne hz

/-- Every ambient realization of the ordinary fifth-power minimal module
forces a block of size at least four at exponent zero. -/
theorem fifth_residue_lower_bound (h : ResidueBound D b)
    (hsub : (scalarOperatorConnection (differentialCoefficients
      FifthFrobenius.rationalOperator)).IsSubquotientOf D) : 4 ≤ b := by
  let u := fun i => emb (PowerSeries.map (Rat.castHom ℂ) (FifthFrobenius.solution i))
  let p : L[X] := C (u 0) + C (u 1) * X + C (u 2) * X^2 + C (u 3) * X^3
  have he : realization p = FifthFrobenius.logarithmicSolution := by
    simp only [p,map_add,map_mul,map_pow,realization_C,realization_X]
    rfl
  obtain ⟨f,hf,hev⟩ := scalar_log_solution (P := FifthFrobenius.rationalOperator) p
    (by rw [he]; exact FifthFrobenius.logarithmicSolution_equation)
  by_contra! hb
  have hz := (h.subquotient hsub).coeff_eq_zero hf
    (Submodule.Quotient.mk (Finsupp.single 0 (1 : QK))) 3 (by omega)
  rw [hev] at hz
  have hp : p.coeff 3 = u 3 := by simp [p,Polynomial.coeff_X_pow]
  rw [hp] at hz
  apply FifthFrobenius.leading_ne_zero
  apply PowerSeries.map_injective (Rat.castHom ℂ) (Rat.castHom ℂ).injective
  apply emb_injective
  rw [map_zero,map_zero]
  exact hz

end
end BinomialPowerSums.GeometricObstruction
