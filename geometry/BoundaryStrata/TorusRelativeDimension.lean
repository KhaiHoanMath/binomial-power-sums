import BoundaryStrata.TorusPolarDivisor
import Hironaka.Scheme.Snc.RelativeDimension
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-! # The exact relative dimension of both polar hypersurfaces

The split torus has its genuine polynomial coordinate coframe.  Localization
and scalar extension retain its relative dimension, and the smooth Cartier
divisor theorem lowers that dimension by one.  This proves the relative
scheme dimension, not only transcendence degree of the coordinate algebra.
-/

namespace BinomialPowerSums.TorusHypersurface
open AlgebraicGeometry CategoryTheory Scheme KaehlerDifferential
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false

private theorem polynomial_standard_dimension (d : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension d ℚ (MvPolynomial (Fin d) ℚ) := by
  have : Algebra.IsStandardSmooth ℚ (MvPolynomial (Fin d) ℚ) :=
    Algebra.IsStandardSmooth.of_basis_kaehlerDifferential (mvPolynomialBasis ℚ (Fin d)) (by
      rintro _ ⟨i,rfl⟩
      exact ⟨MvPolynomial.X i,(mvPolynomialBasis_apply ℚ (Fin d) i).symm⟩)
  apply (Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth d).mpr
  simpa using (mvPolynomialBasis ℚ (Fin d)).mk_eq_rank''.symm

/-- Standard smooth torus coordinates preserve dimension after inverting
the coordinate monomial. -/
theorem torus_standard_dimension (d : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension d ℚ (Torus d) := by
  have := polynomial_standard_dimension d
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin d) ℚ) (Torus d) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away (monomial d)
  simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans ℚ
    (MvPolynomial (Fin d) ℚ) (Torus d) (n := d) (m := 0)

instance ambient_relative_dimension (d : ℕ) : SmoothOfRelativeDimension d (ambientMap d) := by
  have := torus_standard_dimension d
  have : Algebra.IsStandardSmoothOfRelativeDimension d K (Ambient d) := inferInstance
  rw [ambientMap,HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mpr inferInstance

/-- The literal divisor has codimension one in the actual ambient torus. -/
theorem polar_relative_dimension (d : ℕ) (s : Torus d) :
    SmoothOfRelativeDimension (d-1) ((polarDivisor d s).subschemeι≫ambientMap d) :=
  smoothOfRelativeDimension_of_isSmoothDivisor (ambientMap d) d
    (polarDivisor d s) (polarDivisor_smooth_divisor d s)

/-- The exact affine quotient has the same relative dimension as its
closed-subscheme presentation. -/
theorem coordinate_relative_dimension (d : ℕ) (s : Torus d) :
    SmoothOfRelativeDimension (d-1) (Spec.map (CommRingCat.ofHom
      (algebraMap K (GenericHypersurface.CoordinateRing (Torus d) s)))) := by
  let j := GenericHypersurface.inclusion (Torus d) s
  have : SmoothOfRelativeDimension (d-1) ((polarDivisor d s).subschemeι≫ambientMap d) :=
    polar_relative_dimension d s
  have ht := smoothOfRelativeDimension_comp (n := 0) (m := d-1) j.toImage
    ((polarDivisor d s).subschemeι≫ambientMap d)
  change SmoothOfRelativeDimension (0+(d-1))
    (j.toImage≫j.imageι≫ambientMap d) at ht
  rw [Nat.zero_add,← Category.assoc,Scheme.Hom.toImage_imageι] at ht
  simpa only [j,ambientMap,GenericHypersurface.inclusion_over] using ht

/-- For exponent `r=n+2`, the ordinary hypersurface is smooth of
relative dimension `n=r-2`. -/
theorem ordinary_relative_dimension (n : ℕ) : SmoothOfRelativeDimension n (ordinaryMap (n+1)) := by
  change SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom
    (algebraMap K (GenericHypersurface.CoordinateRing (Torus (n+1)) (ordinarySymbol (n+1))))))
  simpa using coordinate_relative_dimension (n+1) (ordinarySymbol (n+1))

/-- For exponent `r=n+2`, the normalized alternating hypersurface is
smooth of relative dimension `n=r-2` over the original field `ℚ(z)`. -/
theorem alternating_relative_dimension (n : ℕ) :
    SmoothOfRelativeDimension n (alternatingMap (n+1)) := by
  change SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom
    (algebraMap K (GenericHypersurface.CoordinateRing (Torus (n+1)) (alternatingSymbol (n+1))))))
  simpa using coordinate_relative_dimension (n+1) (alternatingSymbol (n+1))

/-- Every closed-point local ring has the asserted geometric dimension. -/
theorem ordinary_closed_stalk_dimension (n : ℕ) (x : Spec (.of (OrdinaryRing (n+1))))
    (hx : IsClosed ({x} : Set (Spec (.of (OrdinaryRing (n+1)))))) :
    ringKrullDim ((Spec (.of (OrdinaryRing (n+1)))).presheaf.stalk x)=n := by
  have := ordinary_relative_dimension n
  exact Scheme.ringKrullDim_stalk_of_smoothOfRelativeDimension_of_isClosed (ordinaryMap (n+1)) n hx

theorem alternating_closed_stalk_dimension (n : ℕ) (x : Spec (.of (AlternatingRing (n+1))))
    (hx : IsClosed ({x} : Set (Spec (.of (AlternatingRing (n+1)))))) :
    ringKrullDim ((Spec (.of (AlternatingRing (n+1)))).presheaf.stalk x)=n := by
  have := alternating_relative_dimension n
  exact Scheme.ringKrullDim_stalk_of_smoothOfRelativeDimension_of_isClosed
    (alternatingMap (n+1)) n hx

end
end BinomialPowerSums.TorusHypersurface
