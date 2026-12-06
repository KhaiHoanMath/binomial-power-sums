import BoundaryStrata.EtaleChartFaces
import BinomialPowerSums.CartierCrossingFaceForms
import BinomialPowerSums.EtaleCrossingFrameCoordinates
import Mathlib.Data.Finset.Preimage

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


/-- The global boundary-component labels which give one summand of the
graded residue map. -/
def activeIndices {p : ℕ} (T : ActiveFace (components C.normal) p) : Finset C.Active :=
  T.1.1.preimage C.normal C.normal.injective.injOn

theorem activeIndices_map {p : ℕ} (T : ActiveFace (components C.normal) p) :
    (C.activeIndices T).map C.normal = T.1.1 := by
  ext j
  constructor
  · rintro hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_preimage.mp hi
  · intro hj
    obtain ⟨i,rfl⟩ : ∃ i, C.normal i = j := (Finset.mem_filter.mp (T.2 hj)).2
    exact Finset.mem_map.mpr ⟨i,Finset.mem_preimage.mpr hj,rfl⟩

end
end BinomialPowerSums.BoundaryResolution.SncChartAt

namespace BinomialPowerSums.BoundaryResolution.ResolvedOpen
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData TopologicalSpace CartierCrossing CrossingResidue
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {U X : Scheme} {j : U ⟶ X} [IsOpenImmersion j]
  {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f) (W : R.sequence.last.Opens) {x : (W : Scheme)}
variable (C : SncChartAt (W.ι ≫ R.toBase) (fun i : R.boundary.support.genericPoints =>
  (vanishingIdeal (Closeds.closure {(i : R.sequence.last)})).comap W.ι) x)

/-- The coordinate ring of each summand of the residue is the affine
quotient in a cartesian square over that summand's global stratum. -/
def residueFaceChart {p : ℕ} (T : ActiveFace (components C.normal) p) :
    AffineClosedChart.QuotientChart (C.selectedIdeal (R.reducedComponent) (C.activeIndices T))
      (C.ambient.1.ι ≫ W.ι) C.U (faceIdeal (chartFactor C.normal C.parameters) T.1.1) := by
  simpa only [C.activeIndices_map] using R.actualFace W C (C.activeIndices T)

/-- Every individual index of the residue map has a smooth proper global
scheme, including the ambient stratum at weight zero. -/
theorem residueFace_smoothProper [CharZero k] {p : ℕ} (T : ActiveFace (components C.normal) p) :
    let I := C.selectedIdeal R.reducedComponent (C.activeIndices T)
    Smooth (I.subschemeι ≫ R.toBase) ∧ IsProper (I.subschemeι ≫ R.toBase) :=
  R.actualFace_smoothProper W C (C.activeIndices T)

end
end BinomialPowerSums.BoundaryResolution.ResolvedOpen
