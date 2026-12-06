import BoundaryStrata.EtaleChartApplication

/-! # The open represented by the period chart localization

The inverse image of the entire boundary complement on the affine chart is
exactly the principal open of the product of the active equations.  Thus the
scheme of the localized coordinate ring in the logarithmic comparison is the
restriction of the original period stratum to this chart. -/

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData TopologicalSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {X : Scheme} {ι : Type}
namespace SncChartAt
variable {f : X ⟶ Spec (.of k)} {D : ι → X.IdealSheafData} {x : X} (C : SncChartAt f D x)

private theorem mem_product_basicOpen_iff (l : List C.Active) (y : (C.ambient.1 : Scheme))
    (hy : y ∈ C.U.1) :
    y ∈ (C.ambient.1 : Scheme).basicOpen (l.map C.parameters).prod ↔
      ∀ i ∈ l, y ∈ (C.ambient.1 : Scheme).basicOpen (C.parameters i) := by
  induction l with
  | nil => simp [Scheme.basicOpen_one,hy]
  | cons i l ih => simp [Scheme.basicOpen_mul,ih]

/-- On the chart, inverting the product removes exactly the union of the
given components, including when no components meet the chart. -/
theorem mem_punctured_iff (y : (C.ambient.1 : Scheme)) (hy : y ∈ C.U.1) :
    y ∈ (C.ambient.1 : Scheme).basicOpen C.product ↔ ∀ i, C.ambient.1.ι y ∉ (D i).support := by
  classical
  have hactive (i : C.Active) : C.ambient.1.ι y ∈ (D i.1).support ↔
      y ∉ (C.ambient.1 : Scheme).basicOpen (C.parameters i) := by
    rw [← mem_support_comap_iff_apply (D i.1) C.ambient.1.ι y,
      mem_support_iff_of_mem hy,C.equations i,Scheme.zeroLocus_span,Scheme.zeroLocus_singleton]
    rfl
  have habsent (i : ι) (hi : C.center ∉ ((D i).comap C.ambient.1.ι).support) :
      C.ambient.1.ι y ∉ (D i).support := by
    intro h
    have h' := (mem_support_comap_iff_apply _ C.U.1.ι (⟨y,hy⟩ : (C.U.1 : Scheme))).mpr
      ((mem_support_comap_iff_apply _ C.ambient.1.ι y).mpr h)
    rw [C.absent i hi, support_top] at h'
    exact h'
  unfold product
  rw [C.mem_product_basicOpen_iff _ y hy]
  constructor
  · intro h i
    by_cases hi : C.center ∈ ((D i).comap C.ambient.1.ι).support
    · exact fun hz => (hactive ⟨i,hi⟩).mp hz (h _ (C.indices_all _))
    · exact habsent i hi
  · intro h i _
    exact Classical.byContradiction fun hn => h i.1 ((hactive i).mpr hn)

/-- The actual morphism from the spectrum of the chart algebra to the
resolved ambient scheme. -/
def specChart : Spec C.Ring ⟶ X := C.U.2.fromSpec ≫ C.ambient.1.ι

end SncChartAt

namespace ResolvedOpen
variable [CharZero k] {U X : Scheme} {j : U ⟶ X} [IsOpenImmersion j] {f : X ⟶ Spec (.of k)}
variable (R : ResolvedOpen j f) {x : R.sequence.last}
variable (C : SncChartAt R.toBase (fun i : R.boundary.support.genericPoints =>
  vanishingIdeal (Closeds.closure {(i : R.sequence.last)})) x)

/-- Every point of the boundary belongs to a reduced irreducible component. -/
theorem mem_boundary_iff_component (z : R.sequence.last) : z ∈ R.boundary.support ↔ ∃ i : R.boundary.support.genericPoints,
    z ∈ (vanishingIdeal (Closeds.closure {(i : R.sequence.last)})).support := by
  have := R.smooth
  have := R.proper
  let := R.toBase.isNoetherian_of_field
  constructor
  · intro hz
    obtain ⟨η,hη,hspec⟩ := R.boundary.support.exists_mem_genericPoints_specializes hz
    refine ⟨⟨η,hη⟩,?_⟩
    rw [← SetLike.mem_coe,coe_support_vanishingIdeal]
    exact specializes_iff_mem_closure.mp hspec
  · rintro ⟨η,hz⟩
    rw [← SetLike.mem_coe,coe_support_vanishingIdeal] at hz
    exact (R.boundary.support.isClosed.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr η.2.1)) hz

/-- Pulling the original stratum back to the affine coordinate chart gives
precisely the open `D(product)` used by the de Rham comparison. -/
theorem chart_preimage_complement :
    C.specChart ⁻¹ᵁ R.boundary.support.compl = PrimeSpectrum.basicOpen C.product := by
  apply Opens.ext
  ext y
  have hy : C.U.2.fromSpec y ∈ C.U.1 := by
    exact (Set.ext_iff.mp C.U.2.range_fromSpec _).mp ⟨y,rfl⟩
  have hb : y ∈ PrimeSpectrum.basicOpen C.product ↔
      C.U.2.fromSpec y ∈ (C.ambient.1 : Scheme).basicOpen C.product := by
    rw [← C.U.2.fromSpec_preimage_basicOpen]
    rfl
  change C.ambient.1.ι (C.U.2.fromSpec y) ∉ R.boundary.support ↔ _
  rw [R.mem_boundary_iff_component,not_exists]
  exact (hb.trans (C.mem_punctured_iff _ hy)).symm

/-- The restriction of the resolved period stratum to the affine coordinate
chart is the spectrum of the very localization in the comparison theorem. -/
def chartPunctureIso : ((C.specChart ⁻¹ᵁ R.boundary.support.compl) : Scheme) ≅ Spec (.of C.Punctured) :=
  (Spec C.Ring).isoOfEq (R.chart_preimage_complement C) ≪≫ basicOpenIsoSpecAway C.product

end ResolvedOpen
end
end BinomialPowerSums.BoundaryResolution
