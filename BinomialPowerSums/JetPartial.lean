import BinomialPowerSums.EtaleDerivations
import BinomialPowerSums.SmoothParameterLift
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # Partial derivations on the ambient Laurent field

Extend the derivation with respect to a transcendental coordinate to the
whole extension. The intermediate transcendence basis can be infinite.
-/

namespace BinomialPowerSums.QuarticJet

open RelativePeriodAlgebra
attribute [local instance 2000] Ring.toIntAlgebra
open scoped nonZeroDivisors
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem partial_exists {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K]
    {t : L} (ht : Transcendental K t) :
    ∃ d : Derivation ℤ L L, d t = 1 ∧ ∀ k : K, d (algebraMap K L k) = 0 := by
  let R := RatFunc K
  let e : R →ₐ[K] L := (IntermediateField.adjoin K {t}).val.comp
    (RatFunc.algEquivOfTranscendental t ht).toAlgHom
  let : Algebra R L := e.toAlgebra
  have : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  have : Algebra.FormallySmooth R L := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R L
    have := hs.isAlgebraic_field
    exact .of_algebraicIndependent_of_isSeparable hs.1
  have : Algebra.FormallyEtale (Polynomial K) R :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial K))
  let d := liftEtale R (Polynomial.derivative' (R := K))
  let : Differential R := ⟨d.restrictScalars ℤ⟩
  obtain ⟨P,hP⟩ := SmoothParameterLift.exists_derivation R L
  have he (p : Polynomial K) : P (algebraMap R L (algebraMap (Polynomial K) R p)) =
      algebraMap R L (algebraMap (Polynomial K) R p.derivative) := by
    rw [hP]
    exact congrArg (algebraMap R L) (liftEtale_algebraMap R Polynomial.derivative' p)
  refine ⟨P, ?_, fun a => ?_⟩
  · have hx := he Polynomial.X
    rw [Polynomial.derivative_X,map_one,map_one,RatFunc.algebraMap_X,
      show algebraMap R L RatFunc.X = t from RatFunc.algEquivOfTranscendental_X t ht] at hx
    exact hx
  · have hc := he (Polynomial.C a)
    rw [Polynomial.derivative_C,map_zero,map_zero,RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply] at hc
    exact hc
end
end BinomialPowerSums.QuarticJet
