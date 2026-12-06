import BoundaryStrata.EtaleChartPuncture
import Hironaka.Scheme.BlowUpSequence.PullbackSnc

/-! # Adapted comparison charts in every Zariski neighborhood

For a point and any prescribed open neighborhood, first restrict the SNC
boundary to that neighborhood, then construct an adapted étale chart.
Its image is an open neighborhood of the point contained in the prescribed
one. Its puncture removes precisely the restrictions of the original boundary
components. This gives the cofinality needed for calculations on stalks. -/

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData TopologicalSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X : Scheme} {ι : Type}

/-- Each coordinate chart spectrum maps onto a neighborhood of the point
at which it was constructed. -/
theorem SncChartAt.mem_range_specChart {f : X ⟶ Spec (.of k)} {D : ι → X.IdealSheafData} {x : X}
    (C : SncChartAt f D x) : x ∈ Set.range C.specChart := by
  have hx : (⟨x,C.mem_ambient⟩ : (C.ambient.1 : Scheme)) ∈ Set.range C.U.2.fromSpec := by
    rw [C.U.2.range_fromSpec]
    exact C.mem
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,congrArg (fun z => C.ambient.1.ι z) hy⟩

variable [CharZero k]

/-- In every prescribed open neighborhood there is a chart comparing all
the de Rham groups of the puncture with logarithmic cohomology. It compares
the actual pullbacks of the given family of components. -/
theorem exists_comparedChart_in_open (f : X ⟶ Spec (.of k)) [Smooth f] (E : DivisorFamily X)
    (hE : E.IsSnc) (W : X.Opens) (x : (W : Scheme)) :
    ∃ C : ComparedChart (W.ι ≫ f) (E.comap W.ι).component x,
      let j := C.chart.specChart ≫ W.ι
      IsOpenImmersion j ∧ W.ι x ∈ Set.range j ∧ Set.range j ⊆ W := by
  have h := isSnc_comap_of_smooth f W.ι hE
  obtain ⟨C⟩ := exists_sncChartAt (W.ι ≫ f) (E.comap W.ι) h x
  refine ⟨⟨C,C.zero,C.positive⟩,?_,?_,?_⟩
  · exact inferInstanceAs (IsOpenImmersion ((C.U.2.fromSpec ≫ C.ambient.1.ι) ≫ W.ι))
  · obtain ⟨y,hy⟩ := C.mem_range_specChart
    exact ⟨y,congrArg (fun z => W.ι z) hy⟩
  · rintro _ ⟨y,rfl⟩
    exact (C.specChart y).2

namespace ResolvedOpen
variable {U X : Scheme} {j : U ⟶ X} [IsOpenImmersion j] {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f)

/-- A cofinal family of actual comparisons on the selected resolution. -/
theorem comparedChart_in_every_neighborhood (W : R.sequence.last.Opens) (x : (W : Scheme)) :
    ∃ C : ComparedChart (W.ι ≫ R.toBase)
      (fun i : R.boundary.support.genericPoints =>
        (vanishingIdeal (Closeds.closure {(i : R.sequence.last)})).comap W.ι) x,
      let j := C.chart.specChart ≫ W.ι
      IsOpenImmersion j ∧ W.ι x ∈ Set.range j ∧ Set.range j ⊆ W := by
  have := R.smooth
  have := R.proper
  let := R.toBase.isNoetherian_of_field
  exact exists_comparedChart_in_open R.toBase R.boundary.componentFamily
    ((Hironaka.Sequence.isSncBoundary_iff_isSnc_componentFamily R.toBase R.boundary).mp R.snc) W x

/-- A small index for the adapted affine basis, keeping its neighborhood
and point available for the logarithmic comparison on every basis member. -/
abbrev ChartIndex := (W : R.sequence.last.Opens) × (W : Scheme)

def basisChart (i : R.ChartIndex) := (R.comparedChart_in_every_neighborhood i.1 i.2).choose
abbrev basisChartMap (i : R.ChartIndex) := (R.basisChart i).chart.specChart ≫ i.1.ι

instance basisChartMap_isOpenImmersion (i : R.ChartIndex) : IsOpenImmersion (R.basisChartMap i) :=
  (R.comparedChart_in_every_neighborhood i.1 i.2).choose_spec.1

abbrev basisOpen (i : R.ChartIndex) := (R.basisChartMap i).opensRange

/-- The images of the comparison charts form an actual basis of opens.
Its index type is in the universe of the underlying topological space. -/
theorem isBasis_basisOpen : Opens.IsBasis (Set.range R.basisOpen) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hx
  let i : R.ChartIndex := ⟨W,⟨x,hx⟩⟩
  obtain ⟨_,hmem,hsub⟩ := (R.comparedChart_in_every_neighborhood i.1 i.2).choose_spec
  exact ⟨R.basisOpen i,⟨i,rfl⟩,hmem,hsub⟩

end ResolvedOpen
end
end BinomialPowerSums.BoundaryResolution
