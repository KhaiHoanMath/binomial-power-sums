import BinomialPowerSums.EtaleDerivations
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # A differential field with a formal additive logarithm

Adjoin a transcendental variable with a prescribed derivative in the
coefficient field. Translation of this variable by one fixes the
coefficient field and commutes with the extended derivative.
-/

namespace BinomialPowerSums.FormalLog
open Polynomial RelativePeriodAlgebra
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

variable (F : Type*) [Field F] [Differential F]

abbrev Extension := RatFunc F

local instance : Algebra.FormallyEtale (Polynomial F) (Extension F) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial F))

/-- The coefficient derivative extended by the specified derivative of
the formal logarithm. -/
def derivative (v : F) : Derivation ℤ (Extension F) (Extension F) :=
  liftEtale (Extension F) (Differential.implicitDeriv (C v))

@[instance_reducible] def differential (v : F) : Differential (Extension F) := ⟨derivative F v⟩

theorem derivative_polynomial (v : F) (p : Polynomial F) :
    derivative F v (algebraMap (Polynomial F) (Extension F) p) =
      algebraMap (Polynomial F) (Extension F) (Differential.implicitDeriv (C v) p) :=
  liftEtale_algebraMap _ _ _

@[simp] theorem derivative_coefficient (v a : F) :
    derivative F v (algebraMap F (Extension F) a) =
      algebraMap F (Extension F) a′ := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, derivative_polynomial]
  simp

@[simp] theorem derivative_log (v : F) :
    derivative F v (RatFunc.X : Extension F) = algebraMap F (Extension F) v := by
  rw [← RatFunc.algebraMap_X, derivative_polynomial]
  simp [RatFunc.algebraMap_eq_C]

/-- One formal turn fixes the Laurent coefficient field and adds one
to the logarithm. -/
def turn : Extension F ≃ₐ[F] Extension F :=
  IsFractionRing.algEquivOfAlgEquiv (Polynomial.algEquivAevalXAddC (1 : F))

omit [Differential F] in
@[simp] theorem turn_coefficient (a : F) :
    turn F (algebraMap F (Extension F) a) = algebraMap F (Extension F) a :=
  (turn F).commutes a

omit [Differential F] in
@[simp] theorem turn_log : turn F (RatFunc.X : Extension F) = RatFunc.X + 1 := by
  rw [← RatFunc.algebraMap_X, turn, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  simp

theorem derivative_turn (v : F) (a : Extension F) :
    derivative F v (turn F a) = turn F (derivative F v a) := by
  have hp (p : Polynomial F) :
      derivative F v (turn F (algebraMap (Polynomial F) (Extension F) p)) =
        turn F (derivative F v (algebraMap (Polynomial F) (Extension F) p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq
    | monomial n a =>
      rw [show monomial n a = C a * Polynomial.X ^ n from
        (C_mul_X_pow_eq_monomial (a := a) (n := n)).symm]
      simp only [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
      rw [show RatFunc.C a = algebraMap F (Extension F) a from rfl]
      simp only [turn_coefficient,turn_log,Derivation.leibniz,Derivation.leibniz_pow,
        derivative_coefficient,derivative_log,map_add,Derivation.map_one_eq_zero,
        add_zero,smul_eq_mul,map_mul,map_pow,map_nsmul]
  induction a using RatFunc.induction_on with
  | f p q _ =>
    simp only [map_div₀,Derivation.leibniz_div,smul_eq_mul,map_sub,map_mul,map_pow,map_inv₀,hp]

end
end BinomialPowerSums.FormalLog
