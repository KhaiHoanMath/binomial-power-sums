import BinomialPowerSums.FormalLogExtension

/-!
# Arbitrary constant translations of a formal logarithm

Translation by a differential constant is a differential automorphism of
the formal logarithm field. The translations satisfy the additive group
law. The argument is by exact polynomial identities and the quotient rule.
-/

namespace BinomialPowerSums.FormalLog

open Polynomial
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000
set_option maxHeartbeats 200000

variable (F : Type*) [Field F]

def translation (c : F) : Extension F ≃ₐ[F] Extension F :=
  IsFractionRing.algEquivOfAlgEquiv (Polynomial.algEquivAevalXAddC c)

@[simp] theorem translation_coefficient (c a : F) :
    translation F c (algebraMap F (Extension F) a) = algebraMap F (Extension F) a :=
  (translation F c).commutes a

@[simp] theorem translation_log (c : F) :
    translation F c (RatFunc.X : Extension F) =
      RatFunc.X + algebraMap F (Extension F) c := by
  rw [← RatFunc.algebraMap_X,translation,IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  simp

/-- A coefficient-field algebra homomorphism of the logarithm field is
determined by the image of the logarithm. -/
theorem algHom_ext_log (σ τ : Extension F →ₐ[F] Extension F)
    (h : σ RatFunc.X = τ RatFunc.X) : σ = τ := by
  have hp (p : Polynomial F) :
      σ (algebraMap (Polynomial F) (Extension F) p) =
        τ (algebraMap (Polynomial F) (Extension F) p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,hp,hq]
    | monomial n a =>
      rw [show monomial n a = C a * Polynomial.X ^ n from
        (C_mul_X_pow_eq_monomial (a := a) (n := n)).symm]
      simp only [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
      rw [show RatFunc.C a = algebraMap F (Extension F) a from rfl]
      rw [σ.commutes,τ.commutes,h]
  apply AlgHom.ext
  intro x
  induction x using RatFunc.induction_on with
  | f p q _ => simp only [map_div₀,hp]

@[simp] theorem translation_zero (x : Extension F) : translation F 0 x = x := by
  have h := algHom_ext_log F (translation F 0).toAlgHom (AlgHom.id F (Extension F))
    (by simp)
  exact DFunLike.congr_fun h x

theorem translation_add (c d : F) (x : Extension F) :
    translation F (c+d) x = translation F c (translation F d x) := by
  have h := algHom_ext_log F (translation F (c+d)).toAlgHom
    ((translation F c).toAlgHom.comp (translation F d).toAlgHom) (by
      change translation F (c+d) RatFunc.X =
        translation F c (translation F d RatFunc.X)
      simp only [translation_log,map_add,translation_coefficient,add_assoc])
  exact DFunLike.congr_fun h x

@[simp] theorem translation_one : translation F 1 = turn F := rfl

variable [Differential F]

/-- Arbitrary constant translation commutes with the prescribed
derivative of the formal logarithm. -/
theorem derivative_translation (v c : F) (hc : c′ = 0) (a : Extension F) :
    derivative F v (translation F c a) = translation F c (derivative F v a) := by
  have hp (p : Polynomial F) :
      derivative F v (translation F c (algebraMap (Polynomial F) (Extension F) p)) =
        translation F c (derivative F v (algebraMap (Polynomial F) (Extension F) p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq
    | monomial n a =>
      rw [show monomial n a = C a * Polynomial.X ^ n from
        (C_mul_X_pow_eq_monomial (a := a) (n := n)).symm]
      simp only [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
      rw [show RatFunc.C a = algebraMap F (Extension F) a from rfl]
      simp only [translation_coefficient,translation_log,Derivation.leibniz,
        Derivation.leibniz_pow,derivative_coefficient,derivative_log,map_add,hc,
        map_zero,add_zero,smul_eq_mul,map_mul,map_pow,map_nsmul]
  induction a using RatFunc.induction_on with
  | f p q _ =>
    simp only [map_div₀,Derivation.leibniz_div,smul_eq_mul,map_sub,map_mul,map_pow,map_inv₀,hp]

end
end BinomialPowerSums.FormalLog
