import BoundaryStrata.EtaleChartFaces
import BinomialPowerSums.CartierCrossingFaceForms
import BinomialPowerSums.EtaleCrossingFrameCoordinates

/-! # The residue modules of an actual resolved SNC chart

The degree p+q, weight-p quotient of the intrinsic logarithmic lattice is
the product of q-form modules on the p-fold affine intersections. All flatness,
cancellation and coordinate hypotheses follow from the chart's étale map. -/

namespace BinomialPowerSums.BoundaryResolution.SncChartAt
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData TopologicalSpace KaehlerDifferential
  ProductLogResidue.SplitLaurent LogBoundary CrossingResidue CartierCrossing
open scoped ExteriorAlgebra Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X : Scheme} {ι : Type}
variable {f : X ⟶ Spec (.of k)} {D : ι → X.IdealSheafData} {x : X} (C : SncChartAt f D x)
local instance : Algebra k C.Ring := C.algebra

/-- The actual positive weight quotient on the chart, expressed as ordinary
Kähler forms on the selected intersections. The finite list of active divisors
and the localization are those of the chosen resolved period chart. -/
def residueForms (w q : ℕ) :
    ExteriorGrade (K:=k) C.Ring C.units (w+1+q) w ≃ₗ[C.Ring]
      ((T : ActiveFace (components C.normal) (w+1)) →
        ⋀[FaceRing (chartFactor C.normal C.parameters) T.1.1]^q
          Ω[FaceRing (chartFactor C.normal C.parameters) T.1.1⁄k]) := by
  let := Fintype.ofInjective C.normal C.normal.injective
  let P := MvPolynomial (Fin C.dim) k
  let := (MvPolynomial.aeval (R:=k) C.coords).toRingHom.toAlgebra
  have : Algebra.Etale P C.Ring := (etale_toAffineSpace_iff (C.ambient.1.ι ≫ f) C.U.2 C.coords).mp C.etale
  have hcoords (j : C.Active) : algebraMap P C.Ring (MvPolynomial.X (C.normal j)) = C.parameters j :=
    MvPolynomial.aeval_X C.coords (C.normal j)
  have hp : (∏ i, algebraMap P C.Ring (MvPolynomial.X (C.normal i))) = C.product := by
    simp_rw [hcoords]
    exact (Finset.prod_map_toList Finset.univ C.parameters).symm
  have : IsLocalization.Away (∏ i, algebraMap P C.Ring (MvPolynomial.X (C.normal i))) C.Punctured := by
    rw [hp]
    exact inferInstanceAs (IsLocalization.Away C.product C.Punctured)
  refine gradedFaceForms C.product C.normal C.cotangent C.parameters C.units
    (fun i => (componentUnit_val (S:=C.Punctured) C.parameters C.indices C.indices_all i).symm)
    (fun i => C.cotangent_coord (C.normal i)) (injective_chart_localization (k:=k) C.normal C.Punctured) w q ?_
  intro s
  simpa only [hcoords] using transverse_chartFactor (k:=k) (A:=C.Ring) C.normal s Finset.univ (w+1)

end
end BinomialPowerSums.BoundaryResolution.SncChartAt
