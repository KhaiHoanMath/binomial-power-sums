import BinomialPowerSums.GenericHypersurface

/-! # The exact defining ideal of the generic hypersurface

The generic-fibre construction is identified with the quotient of the scalar
extension by the single equation `1 - z S`.  In particular, it keeps the
entire scheme structure, rather than only the points satisfying the equation.
-/

namespace BinomialPowerSums.GenericHypersurface

open scoped TensorProduct
noncomputable section

variable (R : Type) [CommRing R] [Algebra ℚ R] (S : R)
local notation "K" => RatFunc ℚ

/-- The affine variety after extending scalars from `ℚ` to `ℚ(z)`. -/
abbrev Ambient := K ⊗[ℚ] R

/-- The defining equation in the scalar-extended coordinate algebra. -/
def equationPolynomial : Ambient R :=
  1 - algebraMap K (Ambient R) RatFunc.X * Algebra.TensorProduct.includeRight S

/-- The principal defining ideal, without radical or component extraction. -/
def equationIdeal : Ideal (Ambient R) := Ideal.span {equationPolynomial R S}

/-- The coordinate algebra cut out by `1 - z S = 0`. -/
abbrev CoordinateRing := Ambient R ⧸ equationIdeal R S

/-- Coordinates in the literal hypersurface quotient. -/
def quotientCoordinates : R →ₐ[ℚ] CoordinateRing R S :=
  (Ideal.Quotient.mkₐ ℚ (equationIdeal R S)).comp Algebra.TensorProduct.includeRight

theorem quotient_equation :
    algebraMap K (CoordinateRing R S) RatFunc.X * quotientCoordinates R S S = 1 := by
  have h : Ideal.Quotient.mk (equationIdeal R S) (equationPolynomial R S) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change 1 - algebraMap K (CoordinateRing R S) RatFunc.X *
    quotientCoordinates R S S = 0 at h
  exact (sub_eq_zero.mp h).symm

private def ambientToFiber : Ambient R →ₐ[K] Fiber R S :=
  Algebra.TensorProduct.lift (Algebra.ofId K (Fiber R S)) (coordinates R S)
    (fun _ _ => Commute.all _ _)

private theorem ambientToFiber_equation : ambientToFiber R S (equationPolynomial R S) = 0 := by
  rw [equationPolynomial, map_sub, map_one, map_mul, (ambientToFiber R S).commutes]
  change 1 - algebraMap K (Fiber R S) RatFunc.X *
    (algebraMap K (Fiber R S) 1 * coordinates R S S) = 0
  rw [map_one, one_mul, equation, sub_self]

private def quotientToFiber : CoordinateRing R S →ₐ[K] Fiber R S :=
  Ideal.Quotient.liftₐ (equationIdeal R S) (ambientToFiber R S)
    (by
      have h : equationIdeal R S ≤ RingHom.ker (ambientToFiber R S).toRingHom :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (ambientToFiber_equation R S))
      exact fun a ha => h ha)

private def fiberToQuotient : Fiber R S →ₐ[K] CoordinateRing R S :=
  lift S (quotientCoordinates R S) (quotient_equation R S)

private theorem quotientToFiber_coordinates (a : R) :
    quotientToFiber R S (quotientCoordinates R S a) = coordinates R S a := by
  change algebraMap K (Fiber R S) 1 * coordinates R S a = _
  rw [map_one, one_mul]

private theorem fiberToQuotient_coordinates (a : R) :
    fiberToQuotient R S (coordinates R S a) = quotientCoordinates R S a :=
  lift_coordinates S (quotientCoordinates R S) (quotient_equation R S) a

/-- The generic fibre is precisely the hypersurface quotient over `ℚ(z)`. -/
def presentation : CoordinateRing R S ≃ₐ[K] Fiber R S := by
  refine AlgEquiv.ofAlgHom (quotientToFiber R S) (fiberToQuotient R S) ?_ ?_
  · apply hom_ext S
    intro a
    exact (congrArg (quotientToFiber R S) (fiberToQuotient_coordinates R S a)).trans
      (quotientToFiber_coordinates R S a)
  · apply Ideal.Quotient.algHom_ext
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · ext a
      exact (congrArg (fiberToQuotient R S) (quotientToFiber_coordinates R S a)).trans
        (fiberToQuotient_coordinates R S a)

@[simp] theorem presentation_coordinates (a : R) :
    presentation R S (quotientCoordinates R S a) = coordinates R S a :=
  quotientToFiber_coordinates R S a

/-- A nonempty generic hypersurface in a rational integral affine variety
is integral over `ℚ(z)`.  This does not assert geometric integrality. -/
theorem coordinateRing_domain [IsDomain R] [Nontrivial (CoordinateRing R S)] :
    IsDomain (CoordinateRing R S) := by
  have : Nontrivial (Fiber R S) := (presentation R S).symm.toRingHom.domain_nontrivial
  have : NoZeroDivisors (Family R S) := IsLocalization.noZeroDivisors (Submonoid.powers S)
  let : Algebra (Family R S) (Fiber R S) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization
      (Algebra.algebraMapSubmonoid (Family R S) (nonZeroDivisors (Polynomial ℚ)))
      (Fiber R S) := IsLocalization.tensorRight K _
  have : NoZeroDivisors (Fiber R S) := IsLocalization.noZeroDivisors
    (Algebra.algebraMapSubmonoid (Family R S) (nonZeroDivisors (Polynomial ℚ)))
  have : IsDomain (Fiber R S) := NoZeroDivisors.to_isDomain _
  exact (presentation R S).injective.isDomain (presentation R S).toRingHom

end
end BinomialPowerSums.GenericHypersurface
