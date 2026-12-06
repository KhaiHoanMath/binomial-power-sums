import BoundaryStrata.EtaleChartSheafComparison
import BoundaryStrata.PeriodOpen
import BinomialPowerSums.AffineOpenFormSections
import BinomialPowerSums.DivisorialLogBasisComparison

/-! # The logarithmic de Rham comparison on the resolution
The cofinal adapted affine basis identifies the full logarithmic sheaf complex
with the direct image of relative forms on the original open, up to
quasi-isomorphism. -/
namespace BinomialPowerSums.BoundaryResolution.ResolvedOpen
open AlgebraicGeometry CategoryTheory DivisorialLog Opposite
noncomputable section
variable {k : Type} [Field k] [CharZero k] {U X : Scheme} {j : U ⟶ X} [IsOpenImmersion j]
  {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f)

/-- Comparison for the global sheaf complex on the selected resolution, with
the canonical map induced by inclusion of logarithmic forms. -/
theorem logarithmicComparison : QuasiIso (fullToPunctured R.toBase R.boundary.support.compl) :=
  fullToPunctured_quasiIso_of_basis R.toBase R.boundary.support.compl R.basisOpen R.isBasis_basisOpen
    (fun i n => UniversalExterior.isIso_exteriorUnit_affineOpen R.toBase _ (R.isAffine_puncturedBasisOpen i) n)
    R.basisLogComparison

end
end BinomialPowerSums.BoundaryResolution.ResolvedOpen


namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory RelativeTopDeRham DivisorialLog
noncomputable section
variable {k : Type} [Field k] [CharZero k] {t c : ℕ}

/-- In particular the comparison holds on each of the actual resolved
polynomial strata entering either binomial power sum period. -/
theorem faceModel_logarithmicComparison (B : MvPolynomial (Index t c) k) (v : Fin c → Option Bool)
    (hB : restrictPolynomial v B ≠ 0) :
    QuasiIso (fullToPunctured (faceModel B v hB).toBase (faceModel B v hB).boundary.support.compl) :=
  (faceModel B v hB).logarithmicComparison

end
end BinomialPowerSums.BoundaryResolution
