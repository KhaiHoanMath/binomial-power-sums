import BinomialPowerSums.FifthSymplecticForm
import BinomialPowerSums.FifthComplexSpan

/-!
# The alternating pairing on fifth-power formal solutions

In the actual origin logarithm field the pairings are complex constants.
Every differential automorphism fixing ℂ(z) preserves those values.
No identification of different local solution fields is used here.
-/

namespace BinomialPowerSums.FifthSymplectic.Solutions

open FourthConcomitant RelativePeriodAlgebra PeriodSubquotient
open scoped Differential RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter FifthComplex.rationalAlgebra
attribute [local instance] FifthComplex.parameter FifthComplex.rationalDifferentialAlgebra
attribute [local instance] FifthComplex.logarithmAlgebra FifthComplex.rationalLogarithmTower
attribute [local instance] FifthComplex.laurentLogarithmTower FifthComplex.logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false

abbrev K := FifthComplex.K
abbrev L := FifthComplex.L
abbrev E := FifthComplex.E

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance : DifferentialAlgebra QK E where
  deriv_algebraMap a := by
    change QuarticJet.Frobenius.logDerivative
      (QuarticJet.Frobenius.coefficient (QuarticJet.Frobenius.baseMap a)) =
      QuarticJet.Frobenius.coefficient
        (QuarticJet.Frobenius.baseMap (rationalParameter.deriv a))
    rw [QuarticJet.Frobenius.logDerivative,FormalLog.derivative_coefficient]
    exact congrArg QuarticJet.Frobenius.coefficient
      (QuarticJet.Frobenius.baseMap_derivative a)

def ScalarSolution (y : E) : Prop := equation (extendedOperator E) y = 0

def pair (y z : E) : E := extendedPairing E (jet y) (jet z)

theorem pair_constant {y z : E} (hy : ScalarSolution y) (hz : ScalarSolution z) :
    ∃ c : ℂ, pair y z = algebraMap ℂ E c :=
  FormalLog.Constants.logarithm_constants _ (horizontal E hy hz)

theorem constant_fixed (σ : E ≃ₐ[K] E) (c : ℂ) :
    σ (algebraMap ℂ E c) = algebraMap ℂ E c := by
  have hc : algebraMap ℂ E c = algebraMap K E (algebraMap ℂ K c) := by
    change algebraMap ℂ E c =
      QuarticJet.Frobenius.coefficient (algebraMap K L (algebraMap ℂ K c))
    have hk : algebraMap K L (algebraMap ℂ K c) = algebraMap ℂ L c := by
      rw [RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C]
      change ((Polynomial.C c : K) : L) = algebraMap ℂ L c
      rw [← RatFunc.coe_coe,Polynomial.coe_C,PowerSeries.coe_C]
      exact (LaurentSeries.algebraMap_apply ℂ c).symm
    rw [hk]
    exact IsScalarTower.algebraMap_apply ℂ L E c
  rw [hc,σ.commutes]

theorem pair_automorphism (σ : E ≃ₐ[K] E)
    (hσ : ∀ a : E, (σ a)′ = σ a′) (y z : E) :
    pair (σ y) (σ z) = σ (pair y z) := by
  have hf (a : QK) : σ (algebraMap QK E a) = algebraMap QK E a :=
    (σ.restrictScalars QK).commutes a
  simp [pair,extendedPairing,pairing_apply,jet,hσ,hf]

/-- Every differential automorphism of the actual origin field over
ℂ(z) preserves the alternating values on fifth-power scalar solutions. -/
theorem automorphism_preserves (σ : E ≃ₐ[K] E)
    (hσ : ∀ a : E, (σ a)′ = σ a′)
    {y z : E} (hy : ScalarSolution y) (hz : ScalarSolution z) :
    pair (σ y) (σ z) = pair y z := by
  rw [pair_automorphism σ hσ]
  obtain ⟨c,hc⟩ := pair_constant hy hz
  rw [hc,constant_fixed]

def originSolution (i : Fin 4) : E :=
  (variation QuarticJet.Frobenius.monodromy)^[i.val] FifthFrobenius.logarithmicSolution

private theorem equation_sub (y z : E) :
    equation (extendedOperator E) (y-z) =
      equation (extendedOperator E) y-equation (extendedOperator E) z := by
  simp only [equation,map_sub]
  ring

private theorem equation_turn (y : E) :
    equation (extendedOperator E) (QuarticJet.Frobenius.monodromy y) =
      QuarticJet.Frobenius.monodromy (equation (extendedOperator E) y) := by
  have hc (a : QK) : QuarticJet.Frobenius.monodromy (algebraMap QK E a) =
      algebraMap QK E a := QuarticJet.Frobenius.monodromy.commutes a
  have hd (a : E) : (QuarticJet.Frobenius.monodromy a)′ =
      QuarticJet.Frobenius.monodromy a′ := QuarticJet.Frobenius.monodromy_differential a
  simp [equation,extendedOperator,hd,hc]

theorem originSolution_equation (i : Fin 4) : ScalarSolution (originSolution i) := by
  have hzero : ScalarSolution FifthFrobenius.logarithmicSolution := by
    have hd (a : E) : a′ = QuarticJet.Frobenius.logDerivative a := rfl
    simpa [ScalarSolution,equation,extendedOperator,Fin.sum_univ_succ,
      Function.iterate_succ_apply',add_assoc,hd] using FifthFrobenius.logarithmicSolution_equation
  have hn (n : ℕ) : ScalarSolution
      ((variation QuarticJet.Frobenius.monodromy)^[n] FifthFrobenius.logarithmicSolution) := by
    induction n with
    | zero => exact hzero
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      unfold ScalarSolution at ih ⊢
      rw [variation,equation_sub,equation_turn,ih,map_zero,sub_self]
  exact hn i.val

theorem origin_pair_constant (i j : Fin 4) :
    ∃ c : ℂ, pair (originSolution i) (originSolution j) = algebraMap ℂ E c :=
  pair_constant (originSolution_equation i) (originSolution_equation j)

end
end BinomialPowerSums.FifthSymplectic.Solutions
