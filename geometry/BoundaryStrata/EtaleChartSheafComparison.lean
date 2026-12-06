import BoundaryStrata.EtaleChartQuasiIso
import BoundaryStrata.EtaleChartCofinalPuncture
import BoundaryStrata.EtaleChartFaces
import BinomialPowerSums.DivisorialChartTransport

/-! # Comparison on the actual affine basis of the resolution
Both rings of functions and the map between them are identified with the
coordinate rings of the SNC chart. In particular the open on which the
punctured forms are evaluated is the inverse image of the original stratum. -/
namespace BinomialPowerSums.BoundaryResolution.ResolvedOpen
open AlgebraicGeometry CategoryTheory Scheme TopologicalSpace Opposite DivisorialLog
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [CharZero k] {U X : Scheme} {j : U ⟶ X} [IsOpenImmersion j]
  {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f) (i : R.ChartIndex)

private abbrev C := (R.basisChart i).chart
private abbrev V := R.basisOpen i
private abbrev W := R.boundary.support.compl
private abbrev T := (puncturedOpen (W R) (op (V R i))).unop
local instance : Algebra k (C R i).Ring := (C R i).algebra

private abbrev loc := Spec.map (CommRingCat.ofHom (algebraMap (C R i).Ring (C R i).Punctured))
private abbrev punct := loc R i ≫ R.basisChartMap i

private theorem puncture_image : T R i = punct R i ''ᵁ ⊤ := by
  have e : R.basisChartMap i ⁻¹ᵁ W R = PrimeSpectrum.basicOpen (C R i).product :=
    R.cofinal_preimage_complement i.1 (C R i)
  calc
    T R i = (V R i) ⊓ W R := Opens.functor_map_eq_inf _ _
    _ = R.basisChartMap i ''ᵁ (R.basisChartMap i ⁻¹ᵁ W R) :=
      ((R.basisChartMap i).image_preimage_eq_opensRange_inf _).symm
    _ = R.basisChartMap i ''ᵁ (loc R i).opensRange := by rw [e, Hom.opensRange_localizationAway]
    _ = (punct R i).opensRange := (Hom.opensRange_comp _ _).symm
    _ = punct R i ''ᵁ ⊤ := (punct R i).image_top_eq_opensRange.symm

/-- The intersection with the original open is again affine on every
adapted basis open of the resolution. -/
theorem isAffine_puncturedBasisOpen : IsAffineOpen (puncturedOpen R.boundary.support.compl (op (R.basisOpen i))).unop := by
  change IsAffineOpen (T R i)
  rw [puncture_image]
  exact (isAffineOpen_top _).image_of_isOpenImmersion _

private theorem chart_over : R.basisChartMap i ≫ R.toBase =
    Spec.map (CommRingCat.ofHom (algebraMap k (C R i).Ring)) := by
  change ((C R i).specChart ≫ i.1.ι) ≫ R.toBase = _
  rw [Category.assoc]
  exact (C R i).specChart_over

private theorem puncture_over : punct R i ≫ R.toBase =
    Spec.map (CommRingCat.ofHom (algebraMap k (C R i).Punctured)) := by
  change (loc R i ≫ R.basisChartMap i) ≫ R.toBase = _
  rw [Category.assoc,chart_over]
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  congr 1
  ext c
  exact (IsScalarTower.algebraMap_apply k (C R i).Ring (C R i).Punctured c).symm

private def basisSquare : ChartSquare (IsScalarTower.toAlgHom k (C R i).Ring (C R i).Punctured)
    (toPuncturedRing R.toBase (W R) (op (V R i))) := by
  let h : T R i ≤ V R i := (Opens.functor_map_eq_inf (W R) (V R i)).trans_le inf_le_left
  exact chartSquare_of_images R.toBase _ (R.basisChartMap i) (punct R i)
    (chart_over R i) (puncture_over R i) rfl _ _ h
    (R.basisChartMap i).image_top_eq_opensRange.symm (puncture_image R i)

set_option maxHeartbeats 1400000 in
/-- The sheaf construction on the actual rings of a cofinal affine basis
has the canonical logarithmic comparison quasi-isomorphism in every degree. -/
theorem basisLogComparison : QuasiIso (localLogInclusion R.toBase R.boundary.support.compl (op (R.basisOpen i))) := by
  let C := C R i
  apply localLog_quasiIso_of_square R.toBase _ _ (basisSquare R i) C.units C.dim
    (fun n => C.stable n C.dim) _ C.inclusion_quasiIso
  intro n
  rw [C.ringWeight_eq (R.chartParameters_prime i.1 C)]
  exact (congrArg (Submodule.restrictScalars k)
    (weight_degree_eq_rank (A:=C.Ring) C.logarithmicBasis C.units n)).symm

end
end BinomialPowerSums.BoundaryResolution.ResolvedOpen
