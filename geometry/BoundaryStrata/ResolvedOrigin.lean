import BoundaryStrata.GlobalComparison
import BinomialPowerSums.DivisorialOrigin
import BinomialPowerSums.DivisorialOpenConnection
import BinomialPowerSums.FaceGaussManin

/-! # Geometric origin of the open-face connection

Use the actual boundary of the resolution. Its finite component set
provides all residue targets, and every intersection is smooth and
proper over the parameter field. Restricting to the original face then
identifies the resulting connection with the one in the period complex.
-/

namespace BinomialPowerSums.BoundaryResolution.ResolvedOpen
open AlgebraicGeometry CategoryTheory DivisorialLog RelativeTopDeRham
open ParameterCotangent PeriodSubquotient RelativePeriodAlgebra FaceStratumDeRham
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

variable {V X : Scheme} {j : V ⟶ X} [IsOpenImmersion j] {f : X ⟶ Spec (.of K)}

/-- Logarithmic cohomology on the actual resolution belongs to any
Serre class containing the smooth proper Gauss–Manin connections. -/
theorem log_mem (R : ResolvedOpen j f) (P : DifferentialProperty.{0,0} K) (hP : SerreClosed P)
    (hprop : ContainsSmoothProper P) (q : ℤ) :
    P (logConnection R.toBase R.boundary.support.compl R.adapted_cover q) := by
  have : Smooth R.toBase := R.smooth
  have : IsProper R.toBase := R.proper
  have : IsNoetherian R.sequence.last := R.toBase.isNoetherian_of_field
  have := R.finite_components
  let _ := R.componentOrder
  exact log_property R.toBase R.boundary.support.compl R.components R.component_cover
    R.adapted_cover R.smooth_proper_stratum q hP hprop


/-- The period connection on each affine face has geometric origin. -/
theorem face_property {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
    {i : Spec (.of (FaceRing B E)) ⟶ X} [IsOpenImmersion i]
    (M : ResolvedOpen i f)
    (hi : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing B E))))
    (P : DifferentialProperty.{0,0} K) (hP : SerreClosed P) (hprop : ContainsSmoothProper P)
    (q : ℕ) : P (stratumHyperConnection B E q) := by
  have : IsProper M.toBase := M.proper
  have : Smooth M.toBase := M.smooth
  have hi' := M.openMap_over.trans hi
  let e := openFaceComplexIso M.toBase B E M.openMap hi'
  refine hP.equiv (gaussManinConnection (M.openMap ≫ M.toBase) q) _
    (hypercohomologyIso e.hom q).toLinearEquiv
    (openFaceComplexIso_horizontal B E M.toBase M.openMap hi' q) ?_
  have hU := M.adapted_cover
  rw [← M.openMap_range] at hU
  refine RingComplex.open_property M.toBase q B E M.openMap hi' hU hP ?_
  have hl := M.log_mem P hP hprop q
  revert hU
  rw [M.openMap_range]
  intro hU
  exact hl

end
end BinomialPowerSums.BoundaryResolution.ResolvedOpen
