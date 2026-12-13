import BoundaryStrata.ChartBasis
import BinomialPowerSums.DivisorialFiltrationCohomology
import BinomialPowerSums.DivisorialResidueGluing
import BinomialPowerSums.ClosedStratumCohomology
import BinomialPowerSums.ResolvedComplementMorphisms

/-! # Global de Rham comparison on the resolved proper compactification

The full logarithmic complex computes the de Rham cohomology of the
open affine face. Its filtration stabilizes, and every positive graded
complex has a residue isomorphism to the corresponding normal crossing
intersections. All constructions below use the boundary of the supplied
resolution and its own finite set of irreducible components.
-/

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory TopologicalSpace DivisorialLog
open UniversalExterior RelativeTopDeRham FaceStratumDeRham
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k : Type} [Field k] [CharZero k] {V X : Scheme} {j : V ⟶ X} [IsOpenImmersion j]
  {f : X ⟶ Spec (.of k)}

namespace ResolvedOpen
variable (R : ResolvedOpen j f)

abbrev logComplex := logarithmicComplex R.toBase R.boundary.support.compl

/-- The global logarithmic inclusion on the actual resolution. -/
theorem log_quasiIso : QuasiIso (fullToPunctured R.toBase R.boundary.support.compl) :=
  fullToPunctured_quasiIso _ _ R.adapted_cover

/-- Compactness provides one weight bound for all cochain degrees. -/
theorem log_stabilizes :
    ∃ N : ℕ, ∀ w ≥ N, IsIso (weightToLog R.toBase R.boundary.support.compl w) := by
  have : IsProper R.toBase := R.proper
  have : IsNoetherian R.sequence.last := R.toBase.isNoetherian_of_field
  exact exists_weightToLog_isIso _ _ R.adapted_cover

omit [CharZero k] in
theorem finite_components : Finite R.boundary.support.genericPoints := by
  have : IsProper R.toBase := R.proper
  have : IsNoetherian R.sequence.last := R.toBase.isNoetherian_of_field
  infer_instance

/-- Order the entire component set once, including components absent
from a chosen chart. This fixes a uniform residue orientation. -/
@[instance_reducible] def componentOrder : LinearOrder R.boundary.support.genericPoints := by
  have := R.finite_components
  letI := Fintype.ofFinite R.boundary.support.genericPoints
  let e := Fintype.equivFin R.boundary.support.genericPoints
  exact LinearOrder.lift' e e.injective

/-- The residue isomorphism of complexes, with the signed shift. -/
def residueIso (w : ℕ) :
    gradedSheafComplex R.toBase R.boundary.support.compl w ≅
      iteratedDelay (strataComplex R.toBase R.components (w+1)) (w+1) := by
  letI := R.componentOrder
  exact globalResidueIso _ _ _ R.component_cover w

/-- Positive graded hypercohomology is computed on smooth proper
intersections in degree q minus the number of components. -/
def residueHyperIso (w : ℕ) (q : ℤ) :
    hypercohomology (gradedSheafComplex R.toBase R.boundary.support.compl w) q ≅
      strataGroups R.toBase R.components (w+1) (q-(w+1:ℕ)) := by
  have := R.finite_components
  exact gradeHyperIsoOfResidue _ _ _ _ (R.residueIso w) q


/-- The open immersion with image the entire complement. -/
def openMap : V ⟶ R.sequence.last := by
  have := R.unchanged
  exact liftedOpen j R.sequence.composite

instance : IsOpenImmersion R.openMap := by
  have := R.unchanged
  unfold openMap
  infer_instance

omit [CharZero k] in
theorem openMap_range : R.openMap.opensRange = R.boundary.support.compl := by
  have := R.unchanged
  unfold openMap liftedOpen
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

omit [CharZero k] in
theorem openMap_over : R.openMap ≫ R.toBase = j ≫ f := by
  have := R.unchanged
  exact liftedOpen_over_assoc j R.sequence.composite f

variable {t c : ℕ} (B : MvPolynomial (Index t c) k) (E : Set (Fin c × Bool))
    {i : Spec (.of (FaceRing B E)) ⟶ X} [IsOpenImmersion i]
    (M : ResolvedOpen i f)
    (hi : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (FaceRing B E))))

/-- In every integer degree, the logarithmic complex on the resolution
computes the actual de Rham group of the original affine face. -/
def faceLogHyperIso (q : ℤ) :
    hypercohomology M.logComplex q ≅ AffineRegular.hypercohomology (stratumSheafComplex B E) q := by
  have : IsProper M.toBase := M.proper
  exact adaptedFaceHyperIso M.adapted_cover B E M.openMap
    (M.openMap_over.trans hi) M.openMap_range q

end ResolvedOpen
end
end BinomialPowerSums.BoundaryResolution
