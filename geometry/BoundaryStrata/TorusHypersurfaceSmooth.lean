import BoundaryStrata.GenericFiberSmooth
import BinomialPowerSums.TorusHypersurface
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Properties

/-! # Smoothness of both original torus hypersurfaces

For every positive torus dimension, the ordinary and normalized alternating
hypersurfaces are smooth and integral over `ℚ(z)`.  Their defining ideals are
the literal principal ideals `(1-z S)`.  Smoothness follows from regularity
of the generic fibre; explicit algebraic points prove nonemptiness.  The
signed statement is integrality over `ℚ(z)`, not geometric integrality.
-/

namespace BinomialPowerSums.GenericHypersurface

open AlgebraicGeometry CategoryTheory
noncomputable section

variable (R : Type) [CommRing R] [Algebra ℚ R] (S : R)
local notation "K" => RatFunc ℚ

/-- The original hypersurface sits as a closed subscheme of the torus or
affine variety after scalar extension to the parameter field. -/
def inclusion : Spec (.of (CoordinateRing R S)) ⟶ Spec (.of (Ambient R)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (equationIdeal R S)))

instance inclusion_closed : IsClosedImmersion (inclusion R S) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

theorem inclusion_over : inclusion R S ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (Ambient R))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (CoordinateRing R S))) := by
  rw [inclusion, ← Spec.map_comp]
  rfl

/-- A regular finite-type rational affine variety has smooth generic level
hypersurfaces `1-z S=0`, for every regular function `S`. -/
theorem coordinateRing_smooth [Algebra.FiniteType ℚ R] [IsRegularRing R] :
    Algebra.Smooth K (CoordinateRing R S) := by
  have : IsRegularRing (Family R S) :=
    GenericFiber.regular_localization (Submonoid.powers S)
  have : Algebra.Smooth K (Fiber R S) :=
    GenericFiber.smooth_generic_fiber (k := ℚ) (R := Family R S)
  exact Algebra.Smooth.of_equiv (presentation R S).symm

theorem coordinateScheme_smooth [Algebra.FiniteType ℚ R] [IsRegularRing R] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (CoordinateRing R S)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr (coordinateRing_smooth R S)

end
end BinomialPowerSums.GenericHypersurface

namespace BinomialPowerSums.TorusHypersurface

open AlgebraicGeometry
noncomputable section
local notation "K" => RatFunc ℚ

instance torus_regular (d : ℕ) : IsRegularRing (Torus d) :=
  GenericFiber.regular_localization (Submonoid.powers (monomial d))

/-- The original ordinary hypersurface is smooth over its parameter field. -/
theorem ordinary_smooth (d : ℕ) : Algebra.Smooth K (OrdinaryRing d) :=
  GenericHypersurface.coordinateRing_smooth _ _

/-- The normalized alternating hypersurface is smooth over `ℚ(z)` itself. -/
theorem alternating_smooth (d : ℕ) : Algebra.Smooth K (AlternatingRing d) :=
  GenericHypersurface.coordinateRing_smooth _ _

def ordinaryMap (d : ℕ) : Spec (.of (OrdinaryRing d)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (OrdinaryRing d)))

def alternatingMap (d : ℕ) : Spec (.of (AlternatingRing d)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (AlternatingRing d)))

instance ordinary_scheme_smooth (d : ℕ) : Smooth (ordinaryMap d) :=
  GenericHypersurface.coordinateScheme_smooth _ _

instance alternating_scheme_smooth (d : ℕ) : Smooth (alternatingMap d) :=
  GenericHypersurface.coordinateScheme_smooth _ _

/-- Both actual hypersurfaces are smooth nonempty integral varieties over
the original parameter field, uniformly for exponent `r=n+2`. -/
theorem both_smooth_integral (n : ℕ) :
    Smooth (ordinaryMap (n+1)) ∧
    Smooth (alternatingMap (n+1)) ∧
    IsIntegral (Spec (.of (OrdinaryRing (n+1)))) ∧
    IsIntegral (Spec (.of (AlternatingRing (n+1)))) ∧
    Nonempty (Spec (.of (OrdinaryRing (n+1)))) ∧
    Nonempty (Spec (.of (AlternatingRing (n+1)))) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end
end BinomialPowerSums.TorusHypersurface
