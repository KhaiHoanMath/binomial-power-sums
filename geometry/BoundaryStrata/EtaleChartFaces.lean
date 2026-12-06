import BoundaryStrata.EtaleChartPuncture
import BinomialPowerSums.AffineClosedChart
import BinomialPowerSums.CrossingResidueCoefficients
import Hironaka.Scheme.BlowUp.Transform.StrictTransform

/-! # Scheme-theoretic intersections on the affine residue charts

The coordinate face is the base change of the global closed subscheme given
by the sum of the selected component ideals. On the resolution each nonempty
list of selected components therefore comes from a smooth proper stratum. -/
namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Scheme.IdealSheafData TopologicalSpace
  CartierCrossing CrossingResidue
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {Y X : Scheme} {ι : Type}
namespace SncChartAt
variable {f : Y ⟶ Spec (.of k)} {D : ι → Y.IdealSheafData} {x : Y} (C : SncChartAt f D x)

/-- The section algebra of the affine chart is the one induced by its actual
structure morphism to the parameter field. -/
theorem specChart_over :
    letI := C.algebra
    C.specChart ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k C.Ring)) := by
  let := C.algebra
  let g := C.ambient.1.ι ≫ f
  have h := IsAffineOpen.SpecMap_appLE_fromSpec g (isAffineOpen_top (Spec (.of k))) C.U.2 le_top
  rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv,← Spec.map_comp] at h
  change (C.U.2.fromSpec ≫ C.ambient.1.ι) ≫ f = _
  rw [Category.assoc]
  exact h.symm

/-- The coordinate face ideal equals the sum of the actual component
ideals restricted to the chart. -/
theorem faceIdeal_components (F : Finset C.Active) :
    (⨆ i : {j : C.Active // j∈F}, ((D i.1.1).comap C.ambient.1.ι).ideal C.U) =
      faceIdeal (chartFactor C.normal C.parameters) (F.map C.normal) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    rw [C.equations i.1]
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    have h : chartFactor C.normal C.parameters (C.normal i.1) ∈ faceIdeal (chartFactor C.normal C.parameters) (F.map C.normal) :=
      Ideal.subset_span ⟨C.normal i.1,Finset.mem_map.mpr ⟨i.1,i.2,rfl⟩,rfl⟩
    rwa [chartFactor_normal] at h
  · apply Ideal.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hl
    rw [chartFactor_normal]
    apply (le_iSup (fun i : {j : C.Active // j∈F} => ((D i.1.1).comap C.ambient.1.ι).ideal C.U) ⟨i,hi⟩)
    rw [C.equations i]
    exact Ideal.mem_span_singleton_self _


/-- The global ideal of the intersection of the selected components. -/
abbrev selectedIdeal (E : ι → X.IdealSheafData) (F : Finset C.Active) : X.IdealSheafData :=
  ⨆ i : {j : C.Active // j ∈ F}, E i.1.1

/-- The spectrum of the actual face quotient is cartesian over the global
closed stratum, with the canonical quotient morphism to the chart. -/
def faceChart (g : Y ⟶ X) (E : ι → X.IdealSheafData) (hD : ∀ i, D i = (E i).comap g)
    (F : Finset C.Active) : AffineClosedChart.QuotientChart
      (C.selectedIdeal E F) (C.ambient.1.ι ≫ g) C.U (faceIdeal (chartFactor C.normal C.parameters) (F.map C.normal)) := by
  apply AffineClosedChart.quotientChart
  unfold selectedIdeal
  rw [comap_iSup,ideal_iSup,iSup_apply]
  simp only [comap_comp,← hD]
  exact C.faceIdeal_components F

end SncChartAt

namespace ResolvedOpen
variable {U X : Scheme} {j : U ⟶ X} [IsOpenImmersion j]
  {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f)
variable (W : R.sequence.last.Opens) {x : (W : Scheme)}
variable (C : SncChartAt (W.ι ≫ R.toBase) (fun i : R.boundary.support.genericPoints =>
  (vanishingIdeal (Closeds.closure {(i : R.sequence.last)})).comap W.ι) x)

abbrev reducedComponent (i : R.boundary.support.genericPoints) :=
  vanishingIdeal (Closeds.closure {(i : R.sequence.last)})

/-- The closed affine face, including its geometric map to the chosen
global stratum of the resolution. -/
def actualFace (F : Finset C.Active) :=
  C.faceChart W.ι (reducedComponent R) (fun _ => rfl) F

/-- The affine face and its global smooth proper stratum induce the same
map from the parameter field into the quotient algebra. -/
theorem actualFace_over (F : Finset C.Active) :
    letI := C.algebra
    let L := faceIdeal (chartFactor C.normal C.parameters) (F.map C.normal)
    (R.actualFace W C F).toStratum ≫ (C.selectedIdeal (reducedComponent R) F).subschemeι ≫ R.toBase =
      Spec.map (CommRingCat.ofHom (algebraMap k (C.Ring ⧸ L))) := by
  let := C.algebra
  let L := faceIdeal (chartFactor C.normal C.parameters) (F.map C.normal)
  have hw := congrArg (fun φ => φ ≫ R.toBase) (R.actualFace W C F).cartesian.w
  simp only [Category.assoc] at hw
  rw [← hw]
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk L)) ≫ C.U.2.fromSpec ≫ C.ambient.1.ι ≫ W.ι ≫ R.toBase = _
  rw [← Category.assoc C.U.2.fromSpec C.ambient.1.ι (W.ι ≫ R.toBase)]
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk L)) ≫ C.specChart ≫ (W.ι ≫ R.toBase) = _
  rw [C.specChart_over,← Spec.map_comp]
  rfl

set_option maxHeartbeats 1400000 in
/-- Each selection is smooth and proper over the parameter field. The empty
selection gives the resolved ambient scheme itself. -/
theorem actualFace_smoothProper [CharZero k] (F : Finset C.Active) :
    let I := C.selectedIdeal (reducedComponent R) F
    Smooth (I.subschemeι ≫ R.toBase) ∧ IsProper (I.subschemeι ≫ R.toBase) := by
  classical
  by_cases hF : F.Nonempty
  · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hF)
    let e : Fin (m+1) ≃ {j : C.Active // j∈F} := (finCongr hm.symm).trans F.equivFin.symm
    have he : componentIntersection R.boundary (fun i => (e i).1.1) = C.selectedIdeal (reducedComponent R) F :=
      e.iSup_comp (g := fun i => reducedComponent R i.1.1)
    rw [← he]
    exact R.strata m (fun i => (e i).1.1)
  · have hI : C.selectedIdeal (reducedComponent R) F = ⊥ :=
      eq_bot_iff.mpr (iSup_le (fun i => (hF ⟨i.1,i.2⟩).elim))
    have : IsIso (C.selectedIdeal (reducedComponent R) F).subschemeι :=
      (isIso_subschemeι_iff_eq_bot _).mpr hI
    have := R.smooth
    have := R.proper
    exact ⟨inferInstance,inferInstance⟩

end ResolvedOpen
end
end BinomialPowerSums.BoundaryResolution
