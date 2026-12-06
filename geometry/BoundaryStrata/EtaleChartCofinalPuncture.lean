import BoundaryStrata.EtaleChartCofinal

/-! # The original puncture on every cofinal chart -/
namespace BinomialPowerSums.BoundaryResolution.ResolvedOpen
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData TopologicalSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [CharZero k] {U X : Scheme} {j : U ⟶ X} [IsOpenImmersion j]
  {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f) (W : R.sequence.last.Opens)
variable {x : (W : Scheme)} (C : SncChartAt (W.ι ≫ R.toBase) (fun i : R.boundary.support.genericPoints =>
  (vanishingIdeal (Closeds.closure {(i : R.sequence.last)})).comap W.ι) x)

/-- Inverting the chart product on a neighborhood chosen inside any W removes
exactly the restrictions of the original global boundary components. -/
theorem cofinal_preimage_complement :
    (C.specChart ≫ W.ι) ⁻¹ᵁ R.boundary.support.compl = PrimeSpectrum.basicOpen C.product := by
  apply Opens.ext
  ext y
  have hy : C.U.2.fromSpec y ∈ C.U.1 :=
    (Set.ext_iff.mp C.U.2.range_fromSpec _).mp ⟨y,rfl⟩
  have hb : y ∈ PrimeSpectrum.basicOpen C.product ↔
      C.U.2.fromSpec y ∈ (C.ambient.1 : Scheme).basicOpen C.product := by
    rw [← C.U.2.fromSpec_preimage_basicOpen]
    rfl
  change W.ι (C.ambient.1.ι (C.U.2.fromSpec y)) ∉ R.boundary.support ↔ _
  rw [R.mem_boundary_iff_component,not_exists]
  apply Iff.symm
  apply (hb.trans (C.mem_punctured_iff _ hy)).trans
  apply forall_congr'
  intro i
  exact not_congr (mem_support_comap_iff_apply _ W.ι _)

/-- The restriction of the original stratum to the cofinal chart is the
spectrum of the ring on which its logarithmic comparison is proved. -/
def cofinalPunctureIso :
    (((C.specChart ≫ W.ι) ⁻¹ᵁ R.boundary.support.compl) : Scheme) ≅ Spec (.of C.Punctured) :=
  (Spec C.Ring).isoOfEq (R.cofinal_preimage_complement W C) ≪≫ basicOpenIsoSpecAway C.product

end
end BinomialPowerSums.BoundaryResolution.ResolvedOpen
