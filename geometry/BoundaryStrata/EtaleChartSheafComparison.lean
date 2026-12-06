import BoundaryStrata.EtaleChartQuasiIso
import BoundaryStrata.EtaleChartCofinalPuncture
import BoundaryStrata.EtaleChartFaces
import BinomialPowerSums.DivisorialChartTransport
import BinomialPowerSums.DivisorialPrincipalChart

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
local instance : Algebra k (C R i).Ring := (C R i).algebra

/-- The intersection with the original open is affine on every adapted
basis open, since its preimage is precisely the principal localization. -/
theorem isAffine_puncturedBasisOpen : IsAffineOpen (puncturedOpen R.boundary.support.compl (op (R.basisOpen i))).unop := by
  rw [principal_chart_image (W R) (R.basisChartMap i) (C R i).product
    (R.cofinal_preimage_complement i.1 (C R i))]
  exact (isAffineOpen_top _).image_of_isOpenImmersion _

private theorem chart_over : R.basisChartMap i ≫ R.toBase =
    Spec.map (CommRingCat.ofHom (algebraMap k (C R i).Ring)) := by
  change ((C R i).specChart ≫ i.1.ι) ≫ R.toBase = _
  rw [Category.assoc]
  exact (C R i).specChart_over

private def basisSquare : ChartSquare (IsScalarTower.toAlgHom k (C R i).Ring (C R i).Punctured)
    (toPuncturedRing R.toBase (W R) (op (V R i))) :=
  principalChartSquare R.toBase (W R) (R.basisChartMap i) (C R i).product
    (R.cofinal_preimage_complement i.1 (C R i)) (chart_over R i)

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
