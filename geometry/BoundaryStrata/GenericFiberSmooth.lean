import Hironaka.Algebra.RegularSmooth.RegularImpliesSmooth
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Smooth generic fibres of regular rational affine varieties

The generic fibre of a morphism from a regular affine variety to the affine
line is a localization of its coordinate ring.  In characteristic zero it
is therefore smooth over the rational function field.  No smoothness of the
map to the affine line, or information about its critical values, is assumed.
-/

namespace BinomialPowerSums.GenericFiber

open scoped TensorProduct
open AlgebraicGeometry
noncomputable section

universe u

/-- Localizing a regular Noetherian ring preserves regularity. -/
theorem regular_localization {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] [IsRegularRing R] :
    IsRegularRing S := by
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  refine (isRegularRing_iff).mpr fun p _ => ?_
  have : IsLocalization.AtPrime (Localization.AtPrime p)
      (p.comap (algebraMap R S)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ p
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv (p.comap (algebraMap R S)).primeCompl
      (Localization.AtPrime (p.comap (algebraMap R S))) (Localization.AtPrime p)).toRingEquiv

/-- Over a perfect field, a regular affine algebra of finite type is smooth. -/
theorem smooth_of_regular {k R : Type u} [Field k] [PerfectField k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [IsRegularRing R] :
    Algebra.Smooth k R := by
  have : Algebra.FinitePresentation k R :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FormallySmooth k R :=
    Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun p =>
      Algebra.IsSmoothAt.of_isRegularLocalRing_of_perfectField p.asIdeal)
  exact ⟨inferInstance, inferInstance⟩

variable {k R : Type u} [Field k] [CharZero k] [CommRing R]
    [Algebra (Polynomial k) R] [Algebra.FiniteType (Polynomial k) R] [IsRegularRing R]

/-- The coordinate algebra of the generic fibre over `k(t)` is smooth.
The fibre can be empty; no dominance hypothesis is necessary for smoothness. -/
theorem smooth_generic_fiber :
    Algebra.Smooth (RatFunc k) ((RatFunc k) ⊗[Polynomial k] R) := by
  let : Algebra R ((RatFunc k) ⊗[Polynomial k] R) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization
      (Algebra.algebraMapSubmonoid R (nonZeroDivisors (Polynomial k)))
      ((RatFunc k) ⊗[Polynomial k] R) := IsLocalization.tensorRight (RatFunc k) _
  have : IsRegularRing ((RatFunc k) ⊗[Polynomial k] R) := regular_localization
    (Algebra.algebraMapSubmonoid R (nonZeroDivisors (Polynomial k)))
  exact smooth_of_regular

/-- The scheme-theoretic generic fibre is smooth over its parameter field. -/
theorem smooth_generic_fiber_scheme :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap (RatFunc k)
      ((RatFunc k) ⊗[Polynomial k] R)))) := by
  have := smooth_generic_fiber (k := k) (R := R)
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

end
end BinomialPowerSums.GenericFiber
